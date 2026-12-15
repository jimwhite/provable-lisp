# Soundness of the logic, checked in Lean

## The logic

The logic is classical first-order logic with two sorts:

- **Objects** (`obj`): numbers, characters, strings, symbols and conses.
  Quantifiers and equality range over them. An ACL2 formula `p` is a term of
  this sort, and it holds when `p != NIL`.
- **Functions** (`fun`): total functions from objects to objects, with
  application, lambda and a quantifier.

On top of that there are three groups of axioms:

- **Data.** The axioms of Kaufmann and Moore, "A Precise Description of the
  ACL2 Logic" (1998): Booleans, the disjoint types, complex rational
  arithmetic, lists, characters, strings, symbols and the completion axioms.
  Four axioms about the integers are added, and the list of imported Common
  Lisp symbols is left uninterpreted.
- **Induction.** Transfinite induction along `E0-ORD-<` on the `E0-ORDINALP`
  objects, which are notations for the ordinals below ε₀. It holds for every
  formula, not only the quantifier-free ones.
- **Recursion.** `wfrec m b` is the function `R` with `R x = b(R, x)`, where
  the body may call `R` only on arguments whose measure `m` is smaller. Every
  `DEFUN` is a definition built from it, so a definition adds no axiom.

## What is checked

`src/theories/acl2.mm0` is the trusted base of Provable Lisp. This folder
checks, in Lean 4 with Mathlib, that its axioms have a model. It shares no
code with the prover or with mm0.

The result is `ACL2.Model.acl2_has_model` in `ACL2/Sound.lean`:

```lean
theorem acl2_has_model : ∃ S : Sig, Axioms S ∧ ¬ S.valid S.fal
```

There is a structure in which all 201 axioms of `acl2.mm0` are true and `F.`
is not. A proof that MM0 accepts only goes from true statements to true
statements, so no proof from these axioms ends in `F.`.

## Files

| File | What it is |
| --- | --- |
| `gen_spec.py` | Translates `acl2.mm0` to `ACL2/Spec.lean`. |
| `ACL2/Spec.lean` | Generated. `Sig` is a structure for the language (a type per sort, a function per term). `Axioms S` has one field per axiom. Needs only Lean's core. |
| `ACL2/Model.lean` | The objects (complex rationals, characters, strings, symbols, conses) and the primitive functions. |
| `ACL2/Ordinal.lean` | `E0-ORD-<` is well founded on the `E0-ORDINALP` objects, by a strictly monotone map to Mathlib's ordinals. Transfinite induction for any property follows. |
| `ACL2/Sound.lean` | The model `M : Sig`, well-founded recursion for `wfrec`, and `M_axioms : Axioms M`. |
| `ACL2/Encoding.lean` | Separate from the model result: how typed values (numbers, Bools, strings, constructors) become objects, and `enc_injective`, that two values of one type never become the same object. |
| `ACL2.lean` | Checks that the results use only Lean's three standard axioms. |

## Run it

```sh
cd soundness
lake exe cache get      # Mathlib's compiled files, once
lake build              # about 90 s after that
python3 gen_spec.py ../src/theories/acl2.mm0 ACL2/Spec.lean --check
```

After a change to `acl2.mm0`, rerun `gen_spec.py` without `--check` and build
again. A new axiom that the model does not satisfy stops the build at
`M_axioms`, with the axiom's name.

## What you have to trust

- Lean's kernel and Mathlib, and the axioms `propext`, `Classical.choice` and
  `Quot.sound`.
- `gen_spec.py` (about 450 lines): that `Axioms` says what `acl2.mm0` says.
  Each field of `Spec.lean` has the MM0 source above it, to compare by eye.
- How an MM0 axiom is read. For every value of the regular variables (a
  variable `p: wff x` is a function of `x`): if each hypothesis is true for
  every value of the bound variables, the conclusion is true for every value
  of the bound variables. This is the reading under which `ax_gen` is sound.
  That MM0's proofs keep truth in such a structure is MM0's own soundness
  argument. It is not proved here.

## Typed values

A theorem `(= a b)` about typed values is stated in the logic as
`(EQUAL a' b')` on their objects. If two different values had one object, a
false equation would be provable. `ACL2/Encoding.lean` defines the encoding
for any set of datatype declarations (`NIL` and conses for a type with two
constructors of which one has no fields, a tag symbol `ACL2::K-name` and the
list of fields otherwise) and proves `enc_injective`: if each type's
constructors have different names, the encoding is one to one at every type.

This is a theorem about the design, written by hand from `ctor_term`, `tag`
and `shape` in `src/provable/src/logic.rs`. It does not read the Rust code.
`logic.rs` checks the hypothesis itself: it refuses two constructors with one
tag. It does not cover how `match`, the operators and defs are translated.

## What this does not check

- The prover, the `.mm1` proofs and mm0-c. mm0-c checks the proofs; this
  checks the axioms they start from.
- That the axioms are the ones of Kaufmann and Moore's paper, or that they
  agree with ACL2. A model shows the axioms do not contradict each other. It
  does not show they say what was meant.

## The model

- A number is `re + im·i` with `re` and `im` rational. `<` is lexicographic
  on `(re, im)`, which is what Axiom 75 asks for.
- There are 256 characters. A string is a list of them.
- A symbol is a package name that is not empty, and a name. `CL_SYMBOLS` is
  `NIL`, so no symbol is imported into the `"ACL2"` package. (`acl2.mm0`
  leaves `CL_SYMBOLS` uninterpreted.)
- `fun` is all functions from objects to objects, and `wff` is Lean's `Prop`.
- `wfrec m b` is defined by recursion on the measure `m`, along `E0-ORD-<`
  between ordinals. That relation is well founded for any `m`, so `wfrec` is
  total. `wfrec_ax` needs its hypothesis only to know that `m` gives ordinals.
