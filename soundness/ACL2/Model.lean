/-
The intended model of the ACL2 logic of `src/theories/acl2.mm0`.

Objects are complex rationals, characters, strings, symbols and conses.
Functions are all the functions from objects to objects, and formulas are
Lean propositions, so the logic is classical because Lean's is.

Choices the axioms leave open:
* a number is a pair of rationals `re + im i`; it is `RATIONALP` when `im = 0`;
* `<` on numbers is lexicographic on `(re, im)`, as Axiom 75 asks;
* there are 256 characters, and a string is a list of them;
* a symbol is a package name that is not empty and a name. `acl2.mm0` leaves
  `CL_SYMBOLS` (Appendix B of the paper) uninterpreted; here it is `NIL`, so
  no symbol is imported into the `"ACL2"` package.
-/
import Mathlib
import ACL2.Spec

noncomputable section
open Classical

namespace ACL2
namespace Model

abbrev Ch := Fin 256

inductive Obj where
  | num (re im : ℚ)
  | chr (c : Ch)
  | str (s : List Ch)
  | sym (p : Ch) (ps name : List Ch)
  | cons (a b : Obj)

open Obj

instance : Inhabited Obj := ⟨num 0 0⟩

/-! ### Symbols the axioms name -/

/-- `"LISP"`, as first character and rest. -/
abbrev pLISP : List Ch := [73, 83, 80]
abbrev sWITNESS : List Ch := [87, 73, 84, 78, 69, 83, 83]

/-- `LISP::NIL` -/
def nil : Obj := sym 76 pLISP [78, 73, 76]
/-- `LISP::T` -/
def tt : Obj := sym 76 pLISP [84]
/-- `LISP::STRING` -/
def qSTRING : Obj := sym 76 pLISP [83, 84, 82, 73, 78, 71]
/-- `LISP::LIST` -/
def qLIST : Obj := sym 76 pLISP [76, 73, 83, 84]

/-- A proposition as an ACL2 Boolean. -/
def b2o (p : Prop) : Obj := if p then tt else nil

/-- `IF` -/
def ifo (a b c : Obj) : Obj := if a = nil then c else b

/-! ### Parts of an object -/

def re : Obj → ℚ
  | num r _ => r
  | _ => 0

def im : Obj → ℚ
  | num _ i => i
  | _ => 0

def isNum : Obj → Prop
  | num _ _ => True
  | _ => False

def isRat (x : Obj) : Prop := isNum x ∧ im x = 0
def isInt (x : Obj) : Prop := isRat x ∧ ∃ z : ℤ, (z : ℚ) = re x

def isChr : Obj → Prop
  | chr _ => True
  | _ => False

def isStr : Obj → Prop
  | str _ => True
  | _ => False

def isSym : Obj → Prop
  | sym _ _ _ => True
  | _ => False

def isCons : Obj → Prop
  | cons _ _ => True
  | _ => False

def car : Obj → Obj
  | cons a _ => a
  | _ => nil

def cdr : Obj → Obj
  | cons _ b => b
  | _ => nil

def charCode : Obj → ℚ
  | chr c => c.val
  | _ => 0

def denominator (x : Obj) : Obj := if isRat x then num (re x).den 0 else num 1 0
def numerator (x : Obj) : Obj := if isRat x then num (re x).num 0 else num 0 0

/-- `<` on numbers; anything else counts as 0. -/
def lt (a b : Obj) : Prop := re a < re b ∨ (re a = re b ∧ im a < im b)

/-- The character with the code `x`, or character 0. -/
def codeChar (x : Obj) : Ch :=
  if isInt x ∧ 0 ≤ re x ∧ re x < 256 then Fin.ofNat 256 (re x).num.toNat else 0

def ofList : List Obj → Obj
  | [] => nil
  | a :: l => cons a (ofList l)

/-- The characters of a list, with character 0 for what is not a character. -/
def chars : Obj → List Ch
  | cons (chr c) t => c :: chars t
  | cons _ t => 0 :: chars t
  | _ => []

def coerce (a b : Obj) : Obj :=
  if b = qLIST then
    match a with
    | str l => ofList (l.map chr)
    | _ => nil
  else str (chars a)

def intern (a b : Obj) : Obj :=
  match a, b with
  | str n, sym p ps _ => sym p ps n
  | _, _ => nil

def symName : Obj → Obj
  | sym _ _ n => str n
  | _ => str []

def symPkg : Obj → Obj
  | sym p ps _ => str (p :: ps)
  | _ => str []

/-! ### The functions the paper defines by recursion -/

def charListp : Obj → Prop
  | cons a b => isChr a ∧ charListp b
  | x => x = nil

def memberSymbolName (a : Obj) : Obj → Obj
  | cons h t => if a = symName h then cons h t else memberSymbolName a t
  | _ => nil

def makeCharList : Obj → Obj
  | cons h t => cons (if isChr h then h else chr 0) (makeCharList t)
  | _ => nil

/-- A rational, or 0. -/
def rfix (x : Obj) : ℚ := if isRat x then re x else 0

/-- `E0-ORD-<` -/
def olt : Obj → Obj → Prop
  | cons a1 a2, b => isCons b ∧ (olt a1 (car b) ∨ (a1 = car b ∧ olt a2 (cdr b)))
  | a, b => isCons b ∨ rfix a < rfix b

/-- `E0-ORDINALP` -/
def ordp : Obj → Prop
  | cons a b => ordp a ∧ a ≠ num 0 0 ∧ ordp b ∧ (¬ isCons b ∨ ¬ olt a (car b))
  | x => isInt x ∧ 0 ≤ re x

def len : Obj → ℕ
  | cons _ t => 1 + len t
  | _ => 0

def countQ (q : ℚ) : ℕ :=
  if q.den = 1 then q.num.natAbs else q.num.natAbs + q.den

def count : Obj → ℕ
  | cons a b => 1 + (count a + count b)
  | num r i => if i = 0 then countQ r else 1 + (countQ r + countQ i)
  | str l => l.length
  | _ => 0

end Model
end ACL2
