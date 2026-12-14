#!/usr/bin/env python3
"""Translate an MM0 specification into a Lean 4 file that says what a model is.

    gen_spec.py ../src/theories/acl2.mm0 ACL2/Spec.lean          # write
    gen_spec.py ../src/theories/acl2.mm0 ACL2/Spec.lean --check  # compare only

The translation follows the semantics of MM0 (mm0.md, "Semantics"):

  sort s                    a type                         S.s : Type
  provable sort s           and a truth predicate          S.valid : S.s -> Prop
  term t (a: s) ..: r       a function                     S.t : S.s -> .. -> S.r
  term t {x: s} (p: r x)    a function of functions        S.t : (S.s -> S.r) -> ..
  def d .. = $ e $          a Lean definition              Sig.d S .. := [e]
  axiom a ..: $h$ > $c$     a field of `Axioms S`:
        for every value of the regular variables (a variable `p: r x` is
        a function of `x`), if `h` is true for every value of the bound
        variables then `c` is true for every value of the bound variables.

`theorem`s and `def`s without a body are skipped: they are proof obligations
of the .mm1 file, not assumptions. (A skipped def that an axiom used would be
an unknown identifier in Lean.)

Only what acl2.mm0 uses is supported; anything else stops with an error.
"""
import re
import sys

MAX = 2048
APP = 1024

LEAN_SORT = {"fun": "fn"}          # `fun` is a Lean keyword
LEAN_KEYWORDS = {"fun", "at", "from", "have", "show", "then", "else", "if",
                 "do", "in", "let", "match", "with", "where", "end", "open",
                 "by", "def", "theorem", "axiom", "structure", "class",
                 "instance", "namespace", "section", "variable", "universe",
                 "import", "forall", "exists", "Type", "Prop", "Sort", "mut",
                 "valid", "wff", "obj", "fn"}


def die(msg):
    sys.exit("gen_spec.py: " + msg)


def lean_name(n):
    return "«%s»" % n if n in LEAN_KEYWORDS else n


def lean_sort(s):
    return "S." + LEAN_SORT.get(s, s)


# ---------------------------------------------------------------- statements

def statements(text):
    """Split the file into statements (at `;` outside `$..$`), with the doc
    comment lines dropped."""
    lines = [re.sub(r"--.*", "", l) for l in text.split("\n")]
    text = "\n".join(lines)
    out, cur, math = [], [], False
    for ch in text:
        if ch == "$":
            math = not math
        if ch == ";" and not math:
            s = "".join(cur).strip()
            if s:
                out.append(s)
            cur = []
        else:
            cur.append(ch)
    if "".join(cur).strip():
        die("text after the last `;`")
    return out


class Var:
    def __init__(self, name, sort, bound, deps, dummy=False):
        self.name, self.sort, self.bound, self.deps, self.dummy = \
            name, sort, bound, deps, dummy


def parse_binders(s):
    """`(a b: obj) {x .y: obj} (p: wff x)` and the rest of the statement."""
    vars_, pos = [], 0
    while True:
        m = re.match(r"\s*([({])([^(){}]*)([)}])", s[pos:])
        if not m:
            break
        opener, body, closer = m.groups()
        if (opener, closer) not in (("(", ")"), ("{", "}")):
            die("bad binder in: " + s)
        names, ty = body.split(":")
        ty = ty.split()
        sort, deps = ty[0], ty[1:]
        bound = opener == "{"
        if bound and deps:
            die("bound variable with dependencies: " + s)
        for n in names.split():
            dummy = n.startswith(".")
            if dummy and not bound:
                die("dummy outside braces: " + s)
            vars_.append(Var(n.lstrip("."), sort, bound, deps, dummy))
        pos += m.end()
    return vars_, s[pos:].strip()


def math_strings(s):
    parts = re.findall(r"\$([^$]*)\$", s)
    rest = re.sub(r"\$[^$]*\$", "", s).replace(">", "").strip()
    if rest:
        die("unexpected text around formulas: " + s)
    return parts


# ------------------------------------------------------------------ notation

class Spec:
    def __init__(self):
        self.sorts = []            # (name, provable)
        self.terms = {}            # name -> (vars, ret)   terms and defs
        self.prefix = {}           # token -> (term, prec)
        self.infix = {}            # token -> (term, prec, right_assoc)
        self.notation = {}         # first token -> (term, prec, items)
        self.items = []            # ('term'|'def'|'axiom', name, ..., source)
        self.delims = set()

    def tokens(self, math):
        out = []
        for word in math.split():
            cur = ""
            for ch in word:
                if ch in self.delims:
                    if cur:
                        out.append(cur)
                    out.append(ch)
                    cur = ""
                else:
                    cur += ch
            if cur:
                out.append(cur)
        return out


def prec_of(s):
    return MAX if s == "max" else int(s)


class Parser:
    """Operator precedence parser for one math string. The result is a tree
    of ('var', name) and ('app', term, [argument per binder of the term])."""

    def __init__(self, spec, ctx, math):
        self.spec, self.ctx = spec, ctx
        self.toks, self.i = spec.tokens(math), 0
        self.src = math

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def next(self):
        t = self.peek()
        if t is None:
            die("unexpected end of formula: " + self.src)
        self.i += 1
        return t

    def expect(self, t):
        if self.next() != t:
            die("expected `%s` in: %s" % (t, self.src))

    def bound_var(self):
        t = self.next()
        v = self.ctx.get(t)
        if v is None or not v.bound:
            die("`%s` should be a bound variable in: %s" % (t, self.src))
        return ("var", t)

    def arg(self, var, prec):
        return self.bound_var() if var.bound else self.expr(prec)

    def expr(self, prec):
        lhs = self.primary(prec)
        while True:
            t = self.peek()
            if t not in self.spec.infix:
                return lhs
            term, p, right = self.spec.infix[t]
            if p < prec:
                return lhs
            self.next()
            rhs = self.expr(p if right else p + 1)
            lhs = ("app", term, [lhs, rhs])

    def primary(self, prec):
        t = self.next()
        sp = self.spec
        if t == "(":
            e = self.expr(0)
            self.expect(")")
            return e
        if t in sp.prefix:
            term, p = sp.prefix[t]
            vars_ = sp.terms[term][0]
            if vars_ and p < prec:
                die("`%s` needs parentheses in: %s" % (t, self.src))
            args = [self.arg(v, p if k == len(vars_) - 1 else MAX)
                    for k, v in enumerate(vars_)]
            return ("app", term, args)
        if t in sp.notation:
            term, p, items = sp.notation[t]
            if p < prec:
                die("`%s` needs parentheses in: %s" % (t, self.src))
            vars_ = {v.name: v for v in sp.terms[term][0]}
            got = {}
            for kind, val, vp in items:
                if kind == "const":
                    self.expect(val)
                else:
                    got[val] = self.arg(vars_[val], vp)
            return ("app", term, [got[v.name] for v in sp.terms[term][0]])
        if t in self.ctx:
            return ("var", t)
        if t in sp.terms:
            vars_ = sp.terms[t][0]
            if vars_ and prec > APP:
                die("`%s ..` needs parentheses in: %s" % (t, self.src))
            return ("app", t, [self.arg(v, MAX) for v in vars_])
        die("unknown token `%s` in: %s" % (t, self.src))

    def parse(self):
        e = self.expr(0)
        if self.peek() is not None:
            die("unexpected `%s` in: %s" % (self.peek(), self.src))
        return e


# --------------------------------------------------------------- translation

def to_lean(spec, ctx, e):
    """A regular variable that depends on bound variables is a function of
    them; a term that binds variables takes functions."""
    if e[0] == "var":
        v = ctx[e[1]]
        if v.bound or not v.deps:
            return lean_name(v.name)
        return "(%s %s)" % (lean_name(v.name),
                            " ".join(lean_name(d) for d in v.deps))
    _, term, args = e
    vars_ = spec.terms[term][0]
    actual = {v.name: a for v, a in zip(vars_, args)}
    out = ["S." + lean_name(term)]
    for v, a in zip(vars_, args):
        if v.bound:
            continue
        body = to_lean(spec, ctx, a)
        if v.deps:
            binders = " ".join(
                "(%s : %s)" % (lean_name(actual[d][1]), lean_sort(ctx[actual[d][1]].sort))
                for d in v.deps)
            body = "(fun %s => %s)" % (binders, body)
        out.append(body)
    return out[0] if len(out) == 1 else "(" + " ".join(out) + ")"


def var_type(v, by_name):
    doms = [lean_sort(by_name[d].sort) for d in v.deps]
    return " → ".join(doms + [lean_sort(v.sort)])


def regular_binders(vars_):
    by_name = {v.name: v for v in vars_}
    return "".join(" (%s : %s)" % (lean_name(v.name), var_type(v, by_name))
                   for v in vars_ if not v.bound)


def read_spec(text):
    spec = Spec()
    for st in statements(text):
        source = " ".join(st.split())
        kw = st.split()[0]
        if kw == "delimiter":
            for part in math_strings(st[len(kw):]):
                spec.delims |= set(part.split())
            if any(len(d) != 1 for d in spec.delims):
                die("only one-character delimiters are supported")
        elif kw in ("strict", "provable", "pure", "free", "sort"):
            words = st.split()
            if words[-2] != "sort":
                die("bad sort: " + st)
            spec.sorts.append((words[-1], "provable" in words[:-2]))
        elif kw in ("term", "def", "axiom", "theorem"):
            m = re.match(r"(\w+)\s+(\w+)\s*(.*)", st, re.S)
            name = m.group(2)
            vars_, rest = parse_binders(m.group(3))
            if not rest.startswith(":"):
                die("expected `:` in: " + st)
            rest = rest[1:].strip()
            if len({v.name for v in vars_}) != len(vars_):
                die("repeated variable name in: " + st)
            ctx = {v.name: v for v in vars_}
            if kw == "theorem":
                continue
            if kw == "axiom":
                forms = [Parser(spec, ctx, s).parse() for s in math_strings(rest)]
                spec.items.append(("axiom", name, vars_, ctx, forms, source))
                continue
            ret, _, body = rest.partition("=")
            ret = ret.split()
            if len(ret) != 1:
                die("a result that depends on variables is not supported: " + st)
            # dummies are bound inside a def's body; they are not arguments
            spec.terms[name] = ([v for v in vars_ if not v.dummy], ret[0])
            if kw == "term":
                if any(v.dummy for v in vars_):
                    die("dummy in a term: " + st)
                spec.items.append(("term", name, vars_, ret[0], source))
            elif body.strip():
                (math,) = math_strings(body)
                e = Parser(spec, ctx, math).parse()
                spec.items.append(("def", name, vars_, ctx, ret[0], e, source))
            else:
                spec.items.append(("skip", name, source))
        elif kw == "prefix":
            m = re.match(r"prefix\s+(\w+)\s*:\s*\$\s*(\S+)\s*\$\s*prec\s+(\w+)$", st)
            spec.prefix[m.group(2)] = (m.group(1), prec_of(m.group(3)))
        elif kw in ("infixl", "infixr"):
            m = re.match(r"infix[lr]\s+(\w+)\s*:\s*\$\s*(\S+)\s*\$\s*prec\s+(\w+)$", st)
            spec.infix[m.group(2)] = (m.group(1), prec_of(m.group(3)), kw == "infixr")
        elif kw == "notation":
            m = re.match(r"notation\s+(\w+)\s*(.*)", st, re.S)
            term = m.group(1)
            _, rest = parse_binders(m.group(2))
            rest = rest.partition("=")[2]
            raw = re.findall(r"\(\s*\$\s*(\S+)\s*\$\s*:\s*(\w+)\s*\)|(\w+)", rest)
            items = [("const", c, prec_of(p)) if c else ("var", v, None)
                     for c, p, v in raw]
            if not items or items[0][0] != "const":
                die("a notation must start with a constant: " + st)
            first_prec = items[0][2]
            for k, (kind, val, _) in enumerate(items):
                if kind == "var":
                    if k + 1 == len(items):
                        vp = first_prec
                    elif items[k + 1][0] == "const":
                        vp = items[k + 1][2] + 1
                    else:
                        vp = MAX
                    items[k] = ("var", val, vp)
            spec.notation[items[0][1]] = (term, first_prec, items[1:])
        else:
            die("unsupported statement: " + st)
    return spec


def emit(spec, src_name):
    L = []
    w = L.append
    w("/-")
    w("Generated by gen_spec.py from %s. Do not edit." % src_name)
    w("")
    w("`Sig` is a structure for the language of the MM0 file: a type for each")
    w("sort, a function for each term, and what it means for a formula to be true.")
    w("`Axioms S` says that every axiom of the file is true in `S` (see gen_spec.py")
    w("for how an axiom is read). This file needs nothing but Lean's core.")
    w("-/")
    w("")
    w("set_option linter.unusedVariables false")
    w("")
    w("namespace ACL2")
    w("")
    w("structure Sig where")
    for name, provable in spec.sorts:
        w("  %s : Type" % LEAN_SORT.get(name, name))
    provable = [n for n, p in spec.sorts if p]
    if len(provable) != 1:
        die("expected exactly one provable sort")
    w("  /-- The formula is true. -/")
    w("  valid : %s → Prop" % LEAN_SORT.get(provable[0], provable[0]))
    for it in spec.items:
        if it[0] != "term":
            continue
        _, name, vars_, ret, source = it
        by_name = {v.name: v for v in vars_}
        doms = []
        for v in vars_:
            if v.bound:
                continue
            ds = [LEAN_SORT.get(by_name[d].sort, by_name[d].sort) for d in v.deps]
            t = " → ".join(ds + [LEAN_SORT.get(v.sort, v.sort)])
            doms.append("(%s)" % t if ds else t)
        w("  -- %s" % source)
        w("  %s : %s" % (lean_name(name), " → ".join(doms + [LEAN_SORT.get(ret, ret)])))
    w("")
    for it in spec.items:
        if it[0] == "skip":
            w("-- skipped (no body): %s" % it[2])
            w("")
        if it[0] != "def":
            continue
        _, name, vars_, ctx, ret, e, source = it
        w("-- %s" % source)
        w("def Sig.%s (S : Sig)%s : %s :=" % (
            lean_name(name), regular_binders(vars_), lean_sort(ret)))
        w("  %s" % to_lean(spec, ctx, e))
        w("")
    w("structure Axioms (S : Sig) : Prop where")
    for it in spec.items:
        if it[0] != "axiom":
            continue
        _, name, vars_, ctx, forms, source = it
        reg = regular_binders(vars_)
        bound = "".join(" (%s : %s)" % (lean_name(v.name), lean_sort(v.sort))
                        for v in vars_ if v.bound)
        parts = []
        for f in forms:
            body = "S.valid %s" % to_lean(spec, ctx, f)
            parts.append("(∀%s, %s)" % (bound, body) if bound else body)
        stmt = " →\n      ".join(parts)
        w("  -- %s" % source)
        w("  %s :%s\n      %s" % (lean_name(name), " ∀%s," % reg if reg else "", stmt))
    w("")
    w("end ACL2")
    return "\n".join(L) + "\n"


def main():
    args = [a for a in sys.argv[1:] if a != "--check"]
    check = "--check" in sys.argv[1:]
    if len(args) != 2:
        sys.exit(__doc__)
    src, dst = args
    out = emit(read_spec(open(src, encoding="utf-8").read()),
               "src/theories/" + src.rsplit("/", 1)[-1])
    if check:
        if open(dst, encoding="utf-8").read() != out:
            sys.exit("%s is out of date: rerun gen_spec.py" % dst)
        print("%s is up to date" % dst)
    else:
        open(dst, "w", encoding="utf-8").write(out)
        print("wrote %s" % dst)


if __name__ == "__main__":
    main()
