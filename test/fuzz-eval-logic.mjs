#!/usr/bin/env node
// Differential fuzzing of the evaluator against the logic:
//   node test/fuzz-eval-logic.mjs [--seed N] [--files N] [--queries N] [--out DIR] [--verbose]
//   node test/fuzz-eval-logic.mjs --round SEED --queries N --keep DIR    one round again, its file kept
//
// A theorem is proved about the MM0 terms that src/provable/src/logic.rs
// makes from the typed source. Nothing checks that translation: mm0-c checks
// the proof of whatever statement it is given. The evaluator
// (src/provable/src/eval.rs) is a second reading of the same source, so the
// two can be compared.
//
// Each round writes a random file: datatypes (with constructor names that
// differ only in case or punctuation), defs over them (match with nested
// patterns and wildcards, if, let, arithmetic on Nat and Int, recursion on
// lists and on the datatypes), and closed Bool terms `b` (among them every
// two constructors of a type compared). The evaluator says
// whether each `b` is true. Then, with `s` the true one of `b` and `(not b)`:
//
//   (defthm eN () s)                         expected to prove
//   (defthm hN (..) (implies RARE (not s)))  must not prove
//
// RARE is a hypothesis the tester never satisfies, so the tester (which runs
// the evaluator) does not reject hN before the prover tries it. If hN proves
// and mm0-c accepts the file with it alone, the logic proves what the
// evaluator refutes: a VIOLATION, exit status 1, the file kept in --out.
// When neither proves, the prover is too weak there (`weak`), which is no
// error. A panic or an internal error is reported as a CRASH (status 1 too):
// a run that fails this way says nothing about its theorems.
//
// The seed fixes everything, so a run can be repeated. `--self-test` flips the
// evaluator's answer for the first term of each round and passes when a flip
// is reported as a violation: a check that a violation would be seen.

import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const PROVABLE = process.env.PROVABLE ?? join(root, 'src/provable/target/release/provable');
const argv = process.argv.slice(2);
const opt = (name, dflt) => { const i = argv.indexOf(`--${name}`); return i < 0 ? dflt : argv[i + 1]; };
const SEED = Number(opt('seed', 1));
const FILES = Number(opt('files', 20));
const QUERIES = Number(opt('queries', 40));
const VERBOSE = argv.includes('--verbose');
const OUT = opt('out', null);
const SELF_TEST = argv.includes('--self-test'); // the evaluator's answer for one term a round is flipped: it must be reported
const KEEP = opt('keep', null); // a folder for every round's file
const ROUND = opt('round', null); // one round, by the seed a message names

const RARE_PARAMS = '((ra Nat) (rb Nat) (rc Nat))';
const RARE = '(and (= ra 771) (= rb 882) (= rc 993))';

// ---------------------------------------------------------------------------
// random numbers (mulberry32)

let state = 0;
const reseed = (n) => { state = n >>> 0; };
const rnd = () => {
  state = (state + 0x6d2b79f5) >>> 0;
  let t = state;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
const int = (n) => Math.floor(rnd() * n);
const pick = (xs) => xs[int(xs.length)];
const chance = (p) => rnd() < p;

// ---------------------------------------------------------------------------
// types: 'Nat' | 'Int' | 'Bool' | 'String' | ['List', t] | ['Maybe', t] | user type name

const show = (t) => (Array.isArray(t) ? `(${t[0]} ${show(t[1])})` : t);
const same = (a, b) => show(a) === show(b);

function genProgram() {
  const P = { types: [], ctors: {}, defs: [], text: [], words: [], used: new Set(), n: 0 };
  const fresh = (p) => `${p}${P.n++}`;

  // a constructor name: a new word, or a word of the same type again, differing
  // only in case, or only in punctuation that the MM0 name of its tag spells out
  const variants = (w) => {
    const W = w.toUpperCase();
    return [
      [`k${w}`, `K${w}`, `k${W}`, `K${W}`, `k${W[0]}${w.slice(1)}`],
      [`k${w}-`, `k${w}_2d_`, `k${w}2d`, `k${w}_`, `k${w}__`],
      [`k-${w}`, `k_${w}`, `k-${W}`, `k--${w}`, `k_2d_${w}`],
    ];
  };
  const ctorName = (siblings) => {
    for (let tries = 0; tries < 20; tries++) {
      let w, g;
      if (siblings.length && chance(0.5)) {
        const sib = pick(siblings);
        w = sib.w;
        g = chance(0.7) ? sib.g : int(3);
      } else if (P.words.length && chance(0.2)) { w = pick(P.words); g = int(3); }
      else { w = pick('abcdefgh') + pick('mnopqr') + pick(['', 'x', 'y']); P.words.push(w); g = int(3); }
      const v = pick(variants(w)[g]);
      if (!P.used.has(v)) { P.used.add(v); siblings.push({ w, g }); return v; }
    }
    const v = fresh('kz'); P.used.add(v); return v;
  };

  const fieldType = (self, depth = 0) => {
    const r = rnd();
    if (r < 0.22) return 'Nat';
    if (r < 0.34) return 'Int';
    if (r < 0.46) return 'Bool';
    if (r < 0.52) return 'String';
    if (r < 0.64 && P.types.length) return pick(P.types).name;
    if (r < 0.76 && self) return self;
    if (depth < 2) return [pick(['List', 'Maybe']), fieldType(self, depth + 1)];
    return 'Nat';
  };

  const ntypes = 1 + int(3);
  for (let i = 0; i < ntypes; i++) {
    const name = `T${i}`;
    const nctors = 1 + int(4);
    const ctors = [];
    const siblings = [];
    for (let c = 0; c < nctors; c++) {
      const nf = chance(0.3) ? 0 : 1 + int(3);
      // the first constructor has no field of its own type, so the type has a value
      const fields = Array.from({ length: nf }, () => fieldType(c === 0 ? null : name));
      const fixed = fields.map((f) => (c === 0 && show(f).includes(name) ? 'Nat' : f));
      ctors.push({ name: ctorName(siblings), fields: fixed, type: name });
    }
    P.types.push({ name, ctors });
    for (const c of ctors) P.ctors[c.name] = c;
    P.text.push(`(deftype ${name} ${ctors.map((c) => (c.fields.length ? `(${c.name} ${c.fields.map((f, j) => `(f${j} ${show(f)})`).join(' ')})` : c.name)).join(' ')})`);
  }
  return P;
}

const userType = (P, t) => P.types.find((u) => u.name === t);

/// The constructors of a type as { name, fields }, for any matchable type.
function ctorsOf(P, t) {
  if (Array.isArray(t) && t[0] === 'List') return [{ name: 'nil', fields: [] }, { name: 'cons', fields: [t[1], t] }];
  if (Array.isArray(t) && t[0] === 'Maybe') return [{ name: 'none', fields: [] }, { name: 'some', fields: [t[1]] }];
  return userType(P, t)?.ctors ?? null;
}

function someType(P) {
  const r = rnd();
  if (r < 0.25) return 'Nat';
  if (r < 0.37) return 'Int';
  if (r < 0.47) return 'Bool';
  if (r < 0.52) return 'String';
  if (r < 0.75) return pick(P.types).name;
  const inner = pick(['Nat', 'Int', 'Bool', pick(P.types).name]);
  return [pick(['List', 'Maybe']), inner];
}

// ---------------------------------------------------------------------------
// expressions
//
// cx: { P, env: [{name, ty}], rec: null | { name, on: [names], extra: [types] }, n: {v: counter} }

function literal(cx, t, d) {
  const { P } = cx;
  if (t === 'Nat') return String(int(7));
  if (t === 'Int') return String(int(11) - 5);
  if (t === 'Bool') return pick(['true', 'false']);
  if (t === 'String') return JSON.stringify(pick(['', 'a', 'A', 'ab', 'aB', 'a b', 'k-a', 'K-A', 'z~', '0']));
  if (Array.isArray(t) && t[0] === 'List') {
    if (d <= 0 || chance(0.3)) return 'nil';
    const n = 1 + int(3);
    const xs = Array.from({ length: n }, () => gen(cx, t[1], d - 1));
    return chance(0.5) ? `(list ${xs.join(' ')})` : xs.reduceRight((acc, x) => `(cons ${x} ${acc})`, 'nil');
  }
  if (Array.isArray(t) && t[0] === 'Maybe') return d <= 0 || chance(0.3) ? 'none' : `(some ${gen(cx, t[1], d - 1)})`;
  const u = userType(P, t);
  const c = d <= 0 ? u.ctors[0] : pick(u.ctors);
  return c.fields.length ? `(${c.name} ${c.fields.map((f) => gen(cx, f, d - 1)).join(' ')})` : c.name;
}

/// A pattern for a value of type t, binding fresh variables into `binds`.
function pattern(cx, t, depth, binds) {
  const cs = ctorsOf(cx.P, t);
  if (!cs || depth <= 0 || chance(0.5)) {
    if (chance(0.25)) return '_';
    const v = `v${cx.n.v++}`;
    binds.push({ name: v, ty: t });
    return v;
  }
  const c = pick(cs);
  return c.fields.length ? `(${c.name} ${c.fields.map((f) => pattern(cx, f, depth - 1, binds)).join(' ')})` : c.name;
}

function match(cx, t, d, scrut, st, onVar) {
  const cs = ctorsOf(cx.P, st);
  const clauses = [];
  const body = (binds, recOn) => {
    const rec = cx.rec && recOn.length ? { ...cx.rec, on: [...cx.rec.on, ...recOn] } : cx.rec;
    return gen({ ...cx, env: [...cx.env, ...binds], rec }, t, d - 1);
  };
  // some specific clauses first (nested patterns), then one per constructor or a wildcard
  const extra = chance(0.35) ? 1 + int(2) : 0;
  for (let i = 0; i < extra; i++) {
    const binds = [];
    const c = pick(cs);
    if (!c.fields.length) continue;
    const pat = `(${c.name} ${c.fields.map((f) => pattern(cx, f, 2, binds)).join(' ')})`;
    // a pattern of variables only would cover the constructor's own case below
    if (!/[(]/.test(pat.slice(1)) && !c.fields.some((f, j) => ctorsOf(cx.P, f) && /^[a-zA-Z]/.test(pat.slice(1, -1).split(' ')[j + 1] ?? '') && !/^v\d+$/.test(pat.slice(1, -1).split(' ')[j + 1]))) continue;
    clauses.push(`(${pat} ${body(binds, [])})`);
  }
  const upto = chance(0.2) ? int(cs.length) : cs.length;
  cs.slice(0, upto).forEach((c) => {
    const binds = [];
    const recOn = [];
    const pats = c.fields.map((f) => {
      if (chance(0.15)) return '_';
      const v = `v${cx.n.v++}`;
      binds.push({ name: v, ty: f });
      // a field of the matched parameter is smaller: the def may recurse on it
      if (onVar && cx.rec && same(f, cx.rec.ty)) recOn.push(v);
      return v;
    });
    clauses.push(`(${c.fields.length ? `(${c.name} ${pats.join(' ')})` : c.name} ${body(binds, recOn)})`);
  });
  if (upto < cs.length) clauses.push(`(_ ${body([], [])})`);
  return `(match ${scrut} ${clauses.join(' ')})`;
}

function gen(cx, t, d) {
  const { P, env } = cx;
  const vars = env.filter((v) => same(v.ty, t));
  if (d <= 0) return vars.length && chance(0.6) ? pick(vars).name : literal(cx, t, 0);
  const noRec = { ...cx, rec: null };
  const r = rnd();
  if (r < 0.12 && vars.length) return pick(vars).name;
  if (r < 0.2) return literal(cx, t, d);
  if (r < 0.28) return `(if ${gen(noRec, 'Bool', d - 1)} ${gen(cx, t, d - 1)} ${gen(cx, t, d - 1)})`;
  if (r < 0.33) {
    const vt = someType(P);
    const v = `v${cx.n.v++}`;
    return `(let ((${v} ${gen(noRec, vt, d - 1)})) ${gen({ ...cx, env: [...env, { name: v, ty: vt }] }, t, d - 1)})`;
  }
  if (r < 0.45) {
    // match, on a variable when there is one to take apart
    const mv = env.filter((v) => ctorsOf(P, v.ty));
    if (mv.length && chance(0.7)) {
      const v = pick(mv);
      return match(cx, t, d, v.name, v.ty, cx.rec && (cx.rec.root === v.name || cx.rec.on.includes(v.name)));
    }
    const st = pick([pick(P.types).name, ['List', 'Nat'], ['Maybe', pick(['Nat', 'Bool'])]]);
    return match(cx, t, d, gen(noRec, st, d - 1), st, false);
  }
  if (r < 0.55) {
    // a recursive call, on a smaller value
    if (cx.rec && cx.rec.on.length && same(t, cx.rec.ret)) {
      return `(${cx.rec.name} ${pick(cx.rec.on)}${cx.rec.extra.map((e) => ` ${gen(noRec, e, Math.min(d - 1, 1))}`).join('')})`;
    }
  }
  if (r < 0.7) {
    const fs = P.defs.filter((f) => same(f.ret, t));
    if (fs.length) {
      const f = pick(fs);
      return `(${f.name} ${f.params.map((p) => gen(noRec, p, d - 1)).join(' ')})`;
    }
  }
  const g = (u) => gen(cx, u, d - 1);
  if (t === 'Nat') {
    const k = rnd();
    if (k < 0.2) return `(+ ${g('Nat')} ${g('Nat')})`;
    if (k < 0.4) return `(- ${g('Nat')} ${g('Nat')})`;
    if (k < 0.5) return `(* ${g('Nat')} ${literal(cx, 'Nat', 0)})`;
    if (k < 0.62) return `(/ ${g('Nat')} ${g('Nat')})`;
    if (k < 0.74) return `(% ${g('Nat')} ${g('Nat')})`;
    if (k < 0.87) return `(len ${g(['List', pick(['Nat', 'Bool', 'Int'])])})`;
    return `(?? ${g(['Maybe', 'Nat'])} ${g('Nat')})`;
  }
  if (t === 'Int') {
    const k = rnd();
    if (k < 0.35) return `(+ ${g('Int')} ${g('Int')})`;
    if (k < 0.7) return `(- ${g('Int')} ${g('Int')})`;
    if (k < 0.9) return `(* ${g('Int')} ${literal(cx, 'Int', 0)})`;
    return `(?? ${g(['Maybe', 'Int'])} ${g('Int')})`;
  }
  if (t === 'Bool') {
    const k = rnd();
    if (k < 0.3) { const nt = pick(['Nat', 'Int']); return `(${pick(['<', '<=', '>', '>='])} ${g(nt)} ${g(nt)})`; }
    if (k < 0.6) { const et = someType(P); return `(= ${g(et)} ${g(et)})`; }
    if (k < 0.7) return `(not ${g('Bool')})`;
    return `(${pick(['and', 'or', 'implies'])} ${g('Bool')} ${g('Bool')})`;
  }
  if (Array.isArray(t) && t[0] === 'List') {
    if (chance(0.4)) return `(append ${g(t)} ${g(t)})`;
    if (chance(0.5)) return `(cons ${g(t[1])} ${g(t)})`;
  }
  if (Array.isArray(t) && t[0] === 'Maybe') {
    if (chance(0.4)) return `(nth ${g(['List', t[1]])} ${g('Nat')})`;
    if (chance(0.5)) return `(?? ${g(['Maybe', t])} ${g(t)})`;
  }
  return literal(cx, t, d);
}

function genDef(P) {
  const name = `f${P.defs.length}`;
  const ret = someType(P);
  const n = { v: 0 };
  // the first parameter is taken apart; a recursive def recurses on its fields
  const first = chance(0.7) ? pick(P.types).name : ['List', pick(['Nat', 'Int', pick(P.types).name])];
  const others = Array.from({ length: int(3) }, () => someType(P));
  const params = [first, ...others];
  const env = params.map((ty, i) => ({ name: `p${i}`, ty }));
  const recursive = chance(0.6);
  const rec = recursive ? { name, ty: first, ret, root: 'p0', on: [], extra: others } : null;
  const cx = { P, env, rec, n };
  const body = match(cx, ret, 3, 'p0', first, true);
  const text = `(defun ${name} (${env.map((p) => `(${p.name} ${show(p.ty)})`).join(' ')}) ${show(ret)}\n  ${body})`;
  return { name, params, ret, text };
}

// ---------------------------------------------------------------------------
// running provable

function provable(dir, args, timeout = 120_000) {
  const r = spawnSync(PROVABLE, args, { cwd: dir, encoding: 'utf8', timeout, maxBuffer: 1 << 28 });
  return { out: (r.stdout ?? '') + (r.stderr ?? ''), timedOut: r.error?.code === 'ETIMEDOUT' };
}

const HEADER = '#lang provable-lisp\n';

/// The status the gate gives each theorem: { name: 'proven' | 'open' | 'false' | ... }.
function gateStatuses(out) {
  const at = out.lastIndexOf('(gate ');
  const st = {};
  if (at < 0) return st;
  for (const m of out.slice(at).matchAll(/\((\w+) ([eh]\d+)[ )]/g)) st[m[2]] = m[1];
  return st;
}

const tally = { crashes: 0, files: 0, defs: 0, defsRejected: 0, queries: 0, evalErrors: 0, agree: 0, weak: 0, violations: 0, unconfirmed: 0 };
const weakSamples = [];
const violations = [];
const crashes = [];
/// A panic or an internal error is a finding too: it can hide a wrong proof behind a failed run.
const crashed = (out) => /panicked|internal(:| error)/.test(out);
const crash = (seed, what, out, text) => {
  tally.crashes++;
  crashes.push({ seed, what, text, line: out.split('\n').find((l) => crashed(l))?.trim().slice(0, 300) ?? 'no gate line' });
};

function round(seed, dir) {
  reseed(seed);
  const P = genProgram();
  const file = join(dir, 'main.provable');
  const prelude = () => `${HEADER}${P.text.join('\n')}\n`;

  // defs, each kept only if the file with it is still accepted
  const ndefs = 3 + int(5);
  for (let i = 0; i < ndefs; i++) {
    const d = genDef(P);
    writeFileSync(file, `${prelude()}${d.text}\n`);
    const r = provable(dir, ['check', 'main.provable'], 60_000);
    if (crashed(r.out)) crash(seed, `def ${d.name}`, r.out, `${prelude()}${d.text}\n`);
    if (r.timedOut || !/\(gate main\.provable\s+PROVEN\)/.test(r.out)) { tally.defsRejected++; if (VERBOSE) console.log(`  rejected ${d.name}: ${r.out.trim().split('\n').slice(0, 3).join(' ').slice(0, 200)}`); continue; }
    P.defs.push(d);
    P.text.push(d.text);
    tally.defs++;
  }
  writeFileSync(file, prelude());

  // closed Bool terms, and what the evaluator says of each
  const qs = [];
  const terms = [];
  // every two constructors of a type, on the same kind of arguments: different values?
  for (const u of P.types) {
    const cx = { P, env: [], rec: null, n: { v: 0 } };
    const app = (c) => (c.fields.length ? `(${c.name} ${c.fields.map((f) => literal(cx, f, 0)).join(' ')})` : c.name);
    u.ctors.forEach((c, i) => u.ctors.slice(i + 1).forEach((c2) => terms.push(`(= ${app(c)} ${app(c2)})`)));
  }
  for (let i = 0; i < QUERIES; i++) {
    const cx = { P, env: [], rec: null, n: { v: 0 } };
    const k = rnd();
    let b;
    if (k < 0.15) {
      // two plain values of a datatype: are different values different objects?
      const t = pick(P.types).name;
      b = `(= ${literal(cx, t, 1)} ${literal(cx, t, 1)})`;
    } else if (k < 0.75) {
      // an equation at some type, often between a term and one near it
      const t = someType(P);
      b = `(= ${gen(cx, t, 3)} ${gen(cx, t, chance(0.5) ? 3 : 1)})`;
    } else b = gen(cx, 'Bool', 4);
    terms.push(b);
  }
  for (const b of terms) {
    const r = provable(dir, ['ask', 'main.provable', `(eval ${b})`], 20_000);
    const v = r.out.trim();
    if (v !== 'true' && v !== 'false') { tally.evalErrors++; if (VERBOSE && tally.evalErrors <= 6) console.log(`  no value: ${b.slice(0, 120)} => ${v.split('\n').slice(0, 4).join(' ').slice(0, 220)}`); continue; }
    qs.push({ b, value: (v === 'true') !== (SELF_TEST && qs.length === 0) });
  }
  if (!qs.length) return;
  tally.queries += qs.length;

  const thm = (name, q, hidden) => {
    const s = q.value ? q.b : `(not ${q.b})`;
    return hidden
      ? `(defthm ${name} ${RARE_PARAMS} (implies ${RARE} ${q.value ? `(not ${q.b})` : q.b}) :rule-classes nil)`
      : `(defthm ${name} () ${s} :rule-classes nil)`;
  };
  // check the theorems of `list` after `pre`; false when the run crashed
  const judge = (pre, list) => {
    const body = list.map((q, i) => `${thm(`e${i}`, q, false)}\n${thm(`h${i}`, q, true)}`).join('\n');
    writeFileSync(file, `${pre}${body}\n`);
    if (KEEP) { mkdirSync(KEEP, { recursive: true }); writeFileSync(join(KEEP, `round-${seed}.provable`), `${pre}${body}\n`); }
    const r = provable(dir, ['check', 'main.provable', '--verdict'], 600_000);
    const st = gateStatuses(r.out);
    if (crashed(r.out) || !Object.keys(st).length) { crash(seed, 'the theorems', r.out, `${pre}${body}\n`); return false; }
    list.forEach((q, i) => {
      const e = st[`e${i}`], h = st[`h${i}`];
      if (h === 'proven') {
        // confirm with mm0-c on a file with this theorem alone
        const one = `${pre}${thm('h0', q, true)}\n`;
        writeFileSync(join(dir, 'one.provable'), one);
        const c = provable(dir, ['check', 'one.provable', '--verdict'], 600_000);
        if (/\(verdict one\.provable\s+PROVEN\)/.test(c.out)) {
          tally.violations++;
          violations.push({ seed, term: q.b, evaluator: q.value, text: one });
        } else tally.unconfirmed++;
      } else if (e === 'proven') tally.agree++;
      else {
        tally.weak++;
        if (weakSamples.length < 8) weakSamples.push(`${q.value ? q.b : `(not ${q.b})`}   ; seed ${seed}, ${e ?? 'no status'}`);
      }
    });
    return true;
  };
  if (!judge(prelude(), qs)) {
    // the run crashed: the terms that call no def can still be judged, with the types alone
    const types = `${HEADER}${P.text.filter((t) => t.startsWith('(deftype')).join('\n')}\n`;
    judge(types, qs.filter((q) => !/\(f\d+ /.test(q.b)));
  }
  tally.files++;
}

const tmp = mkdtempSync(join(tmpdir(), 'fuzz-eval-logic-'));
try {
  for (let i = 0; i < (ROUND ? 1 : FILES); i++) {
    const seed = ROUND ? Number(ROUND) : SEED * 100003 + i;
    round(seed, tmp);
    if (VERBOSE) console.log(`file ${i} (seed ${seed}): ${JSON.stringify(tally)}`);
  }
} finally {
  rmSync(tmp, { recursive: true, force: true });
}

if (violations.length && OUT) mkdirSync(OUT, { recursive: true });
violations.forEach((v, i) => {
  console.log(`VIOLATION (seed ${v.seed}): the evaluator says ${v.evaluator}, the logic proves the opposite of\n  ${v.term}`);
  if (OUT) { const f = join(OUT, `violation-${i}.provable`); writeFileSync(f, v.text); console.log(`  ${f}`); }
});
crashes.forEach((c, i) => {
  console.log(`CRASH (seed ${c.seed}) on ${c.what}: ${c.line}`);
  if (OUT) { mkdirSync(OUT, { recursive: true }); const f = join(OUT, `crash-${i}.provable`); writeFileSync(f, c.text); console.log(`  ${f}`); }
});
if (VERBOSE && weakSamples.length) console.log(`not proved (some):\n  ${weakSamples.join('\n  ')}`);
console.log(
  `fuzz-eval-logic: ${tally.files} files, ${tally.defs} defs (${tally.defsRejected} rejected), ${tally.queries} terms: ` +
  `${tally.agree} agree, ${tally.weak} not proved, ${tally.violations} violations, ${tally.crashes} crashes` +
  (tally.unconfirmed ? `, ${tally.unconfirmed} proved but not confirmed by mm0-c` : '') + ` (seed ${SEED})`,
);
if (SELF_TEST) {
  // a flip the prover cannot prove either way is not reported, so one report is enough
  const ok = tally.violations > 0 && !tally.crashes;
  console.log(`fuzz-eval-logic self-test: ${ok ? `ok, ${tally.violations} of ${tally.files} flipped answers were reported` : 'FAILED, no flipped answer was reported'}`);
  process.exit(ok ? 0 : 1);
}
process.exit(tally.violations || tally.unconfirmed || tally.crashes ? 1 : 0);
