/-
`M` is the model as a structure for the language of `acl2.mm0`, and
`M_axioms` says every axiom of `acl2.mm0` is true in it.
-/
import ACL2.Ordinal

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Classical

namespace ACL2
namespace Model
open Obj

/-! ### Well-founded recursion -/

/-- `y` has a smaller measure than `x`. -/
def mlt (m : Obj → Obj) (y x : Obj) : Prop := oltp (m y) (m x)

theorem mlt_wf (m : Obj → Obj) : WellFounded (mlt m) := InvImage.wf m oltp_wf

/-- The function with `R x = b g x`, where `g` is `R` below `x` and `NIL` elsewhere. -/
def wfrec (m : Obj → Obj) (b : (Obj → Obj) → Obj → Obj) : Obj → Obj :=
  (mlt_wf m).fix fun x r => b (fun y => if h : mlt m y x then r y h else nil) x

theorem wfrec_eq (m : Obj → Obj) (b : (Obj → Obj) → Obj → Obj) (x : Obj) :
    wfrec m b x = b (fun y => if mlt m y x then wfrec m b y else nil) x := by
  unfold wfrec
  rw [WellFounded.fix_eq]
  congr

/-! ### The model -/

@[reducible, simps] def M : Sig where
  wff := Prop
  obj := Obj
  fn := Obj → Obj
  valid p := p
  im p q := p → q
  not p := ¬ p
  tru := True
  al p := ∀ x, p x
  eq a b := a = b
  ZERO := num 0 0
  ONE := num 1 0
  NIL := nil
  Q_STRING := qSTRING
  W_ACL2 := sym 65 [67, 76, 50] sWITNESS
  W_LISP := sym 76 pLISP sWITNESS
  W_KEYWORD := sym 75 [69, 89, 87, 79, 82, 68] sWITNESS
  W_ACL2_OUTPUT_CHANNEL :=
    sym 65 [67, 76, 50, 45, 79, 85, 84, 80, 85, 84, 45, 67, 72, 65, 78, 78, 69, 76] sWITNESS
  W_ACL2_INPUT_CHANNEL :=
    sym 65 [67, 76, 50, 45, 73, 78, 80, 85, 84, 45, 67, 72, 65, 78, 78, 69, 76] sWITNESS
  W_ACL2_PC := sym 65 [67, 76, 50, 45, 80, 67] sWITNESS
  W_ACL2_USER := sym 65 [67, 76, 50, 45, 85, 83, 69, 82] sWITNESS
  EQUAL a b := b2o (a = b)
  IF := ifo
  BINARY_PLUS a b := num (re a + re b) (im a + im b)
  BINARY_STAR a b := num (re a * re b - im a * im b) (re a * im b + im a * re b)
  UNARY_MINUS a := num (- re a) (- im a)
  UNARY_SLASH a := num (re a / (re a ^ 2 + im a ^ 2)) (- im a / (re a ^ 2 + im a ^ 2))
  LT a b := b2o (lt a b)
  CAR := car
  CDR := cdr
  CHAR_CODE a := num (charCode a) 0
  CHARACTERP a := b2o (isChr a)
  CODE_CHAR a := chr (codeChar a)
  COMPLEX a b := num (rfix a) (rfix b)
  COMPLEX_RATIONALP a := b2o (isNum a ∧ im a ≠ 0)
  COERCE := coerce
  CONS := cons
  CONSP a := b2o (isCons a)
  DENOMINATOR := denominator
  IMAGPART a := num (im a) 0
  INTEGERP a := b2o (isInt a)
  INTERN_IN_PACKAGE_OF_SYMBOL := intern
  NUMERATOR := numerator
  RATIONALP a := b2o (isRat a)
  REALPART a := num (re a) 0
  STRINGP a := b2o (isStr a)
  SYMBOL_NAME := symName
  SYMBOL_PACKAGE_NAME := symPkg
  SYMBOLP a := b2o (isSym a)
  CL_SYMBOLS := nil
  CHARACTER_LISTP a := b2o (charListp a)
  MEMBER_SYMBOL_NAME := memberSymbolName
  MAKE_CHARACTER_LIST := makeCharList
  E0_ORD_LT a b := b2o (olt a b)
  E0_ORDINALP a := b2o (ordp a)
  LEN a := num (len a) 0
  ACL2_COUNT a := num (count a) 0
  app f a := f a
  lam a := a
  alf p := ∀ g, p g
  wfrec := wfrec

/-! ### Parts of each kind of object -/

@[simp] theorem re_num (r i : ℚ) : re (num r i) = r := by
  simp [re, nil, isRat, isInt, isNum, re, im]
@[simp] theorem re_chr (c : Ch) : re (chr c) = 0 := by
  simp [re, nil, isRat, isInt, isNum, re, im]
@[simp] theorem re_str (l : List Ch) : re (str l) = 0 := by
  simp [re, nil, isRat, isInt, isNum, re, im]
@[simp] theorem re_sym (p : Ch) (ps n : List Ch) : re (sym p ps n) = 0 := by
  simp [re, nil, isRat, isInt, isNum, re, im]
@[simp] theorem re_cons (a b : Obj) : re (cons a b) = 0 := by
  simp [re, nil, isRat, isInt, isNum, re, im]
@[simp] theorem re_nil : re nil = 0 := by
  simp [re, nil, isRat, isInt, isNum, re, im]
@[simp] theorem im_num (r i : ℚ) : im (num r i) = i := by
  simp [im, nil, isRat, isInt, isNum, re, im]
@[simp] theorem im_chr (c : Ch) : im (chr c) = 0 := by
  simp [im, nil, isRat, isInt, isNum, re, im]
@[simp] theorem im_str (l : List Ch) : im (str l) = 0 := by
  simp [im, nil, isRat, isInt, isNum, re, im]
@[simp] theorem im_sym (p : Ch) (ps n : List Ch) : im (sym p ps n) = 0 := by
  simp [im, nil, isRat, isInt, isNum, re, im]
@[simp] theorem im_cons (a b : Obj) : im (cons a b) = 0 := by
  simp [im, nil, isRat, isInt, isNum, re, im]
@[simp] theorem im_nil : im nil = 0 := by
  simp [im, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isNum_num (r i : ℚ) : isNum (num r i) := by
  simp [isNum, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isNum_chr (c : Ch) : ¬ isNum (chr c) := by
  simp [isNum, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isNum_str (l : List Ch) : ¬ isNum (str l) := by
  simp [isNum, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isNum_sym (p : Ch) (ps n : List Ch) : ¬ isNum (sym p ps n) := by
  simp [isNum, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isNum_cons (a b : Obj) : ¬ isNum (cons a b) := by
  simp [isNum, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isNum_nil : ¬ isNum nil := by
  simp [isNum, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isChr_num (r i : ℚ) : ¬ isChr (num r i) := by
  simp [isChr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isChr_chr (c : Ch) : isChr (chr c) := by
  simp [isChr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isChr_str (l : List Ch) : ¬ isChr (str l) := by
  simp [isChr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isChr_sym (p : Ch) (ps n : List Ch) : ¬ isChr (sym p ps n) := by
  simp [isChr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isChr_cons (a b : Obj) : ¬ isChr (cons a b) := by
  simp [isChr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isChr_nil : ¬ isChr nil := by
  simp [isChr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isStr_num (r i : ℚ) : ¬ isStr (num r i) := by
  simp [isStr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isStr_chr (c : Ch) : ¬ isStr (chr c) := by
  simp [isStr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isStr_str (l : List Ch) : isStr (str l) := by
  simp [isStr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isStr_sym (p : Ch) (ps n : List Ch) : ¬ isStr (sym p ps n) := by
  simp [isStr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isStr_cons (a b : Obj) : ¬ isStr (cons a b) := by
  simp [isStr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isStr_nil : ¬ isStr nil := by
  simp [isStr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isSym_num (r i : ℚ) : ¬ isSym (num r i) := by
  simp [isSym, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isSym_chr (c : Ch) : ¬ isSym (chr c) := by
  simp [isSym, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isSym_str (l : List Ch) : ¬ isSym (str l) := by
  simp [isSym, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isSym_sym (p : Ch) (ps n : List Ch) : isSym (sym p ps n) := by
  simp [isSym, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isSym_cons (a b : Obj) : ¬ isSym (cons a b) := by
  simp [isSym, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isSym_nil : isSym nil := by
  simp [isSym, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isCons_num (r i : ℚ) : ¬ isCons (num r i) := by
  simp [isCons, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isCons_chr (c : Ch) : ¬ isCons (chr c) := by
  simp [isCons, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isCons_str (l : List Ch) : ¬ isCons (str l) := by
  simp [isCons, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isCons_sym (p : Ch) (ps n : List Ch) : ¬ isCons (sym p ps n) := by
  simp [isCons, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isCons_cons (a b : Obj) : isCons (cons a b) := by
  simp [isCons, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isCons_nil : ¬ isCons nil := by
  simp [isCons, nil, isRat, isInt, isNum, re, im]
@[simp] theorem car_num (r i : ℚ) : car (num r i) = nil := by
  simp [car, nil, isRat, isInt, isNum, re, im]
@[simp] theorem car_chr (c : Ch) : car (chr c) = nil := by
  simp [car, nil, isRat, isInt, isNum, re, im]
@[simp] theorem car_str (l : List Ch) : car (str l) = nil := by
  simp [car, nil, isRat, isInt, isNum, re, im]
@[simp] theorem car_sym (p : Ch) (ps n : List Ch) : car (sym p ps n) = nil := by
  simp [car, nil, isRat, isInt, isNum, re, im]
@[simp] theorem car_cons (a b : Obj) : car (cons a b) = a := by
  simp [car, nil, isRat, isInt, isNum, re, im]
@[simp] theorem car_nil : car nil = nil := by
  simp [car, nil, isRat, isInt, isNum, re, im]
@[simp] theorem cdr_num (r i : ℚ) : cdr (num r i) = nil := by
  simp [cdr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem cdr_chr (c : Ch) : cdr (chr c) = nil := by
  simp [cdr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem cdr_str (l : List Ch) : cdr (str l) = nil := by
  simp [cdr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem cdr_sym (p : Ch) (ps n : List Ch) : cdr (sym p ps n) = nil := by
  simp [cdr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem cdr_cons (a b : Obj) : cdr (cons a b) = b := by
  simp [cdr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem cdr_nil : cdr nil = nil := by
  simp [cdr, nil, isRat, isInt, isNum, re, im]
@[simp] theorem charCode_num (r i : ℚ) : charCode (num r i) = 0 := by
  simp [charCode, nil, isRat, isInt, isNum, re, im]
@[simp] theorem charCode_chr (c : Ch) : charCode (chr c) = c.val := by
  simp [charCode, nil, isRat, isInt, isNum, re, im]
@[simp] theorem charCode_str (l : List Ch) : charCode (str l) = 0 := by
  simp [charCode, nil, isRat, isInt, isNum, re, im]
@[simp] theorem charCode_sym (p : Ch) (ps n : List Ch) : charCode (sym p ps n) = 0 := by
  simp [charCode, nil, isRat, isInt, isNum, re, im]
@[simp] theorem charCode_cons (a b : Obj) : charCode (cons a b) = 0 := by
  simp [charCode, nil, isRat, isInt, isNum, re, im]
@[simp] theorem charCode_nil : charCode nil = 0 := by
  simp [charCode, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isRat_num (r i : ℚ) : isRat (num r i) ↔ i = 0 := by
  simp [isRat, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isRat_chr (c : Ch) : ¬ isRat (chr c) := by
  simp [isRat, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isRat_str (l : List Ch) : ¬ isRat (str l) := by
  simp [isRat, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isRat_sym (p : Ch) (ps n : List Ch) : ¬ isRat (sym p ps n) := by
  simp [isRat, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isRat_cons (a b : Obj) : ¬ isRat (cons a b) := by
  simp [isRat, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isRat_nil : ¬ isRat nil := by
  simp [isRat, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isInt_num (r i : ℚ) : isInt (num r i) ↔ i = 0 ∧ ∃ z : ℤ, (z : ℚ) = r := by
  simp [isInt, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isInt_chr (c : Ch) : ¬ isInt (chr c) := by
  simp [isInt, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isInt_str (l : List Ch) : ¬ isInt (str l) := by
  simp [isInt, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isInt_sym (p : Ch) (ps n : List Ch) : ¬ isInt (sym p ps n) := by
  simp [isInt, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isInt_cons (a b : Obj) : ¬ isInt (cons a b) := by
  simp [isInt, nil, isRat, isInt, isNum, re, im]
@[simp] theorem isInt_nil : ¬ isInt nil := by
  simp [isInt, nil, isRat, isInt, isNum, re, im]
@[simp] theorem rfix_num (r i : ℚ) : rfix (num r i) = if i = 0 then r else 0 := by
  simp [rfix, nil, isRat, isInt, isNum, re, im]
@[simp] theorem rfix_chr (c : Ch) : rfix (chr c) = 0 := by
  simp [rfix, nil, isRat, isInt, isNum, re, im]
@[simp] theorem rfix_str (l : List Ch) : rfix (str l) = 0 := by
  simp [rfix, nil, isRat, isInt, isNum, re, im]
@[simp] theorem rfix_sym (p : Ch) (ps n : List Ch) : rfix (sym p ps n) = 0 := by
  simp [rfix, nil, isRat, isInt, isNum, re, im]
@[simp] theorem rfix_cons (a b : Obj) : rfix (cons a b) = 0 := by
  simp [rfix, nil, isRat, isInt, isNum, re, im]
@[simp] theorem rfix_nil : rfix nil = 0 := by
  simp [rfix, nil, isRat, isInt, isNum, re, im]
@[simp] theorem nil_ne_num (r i : ℚ) : nil ≠ num r i := by simp [nil]
@[simp] theorem nil_ne_chr (c : Ch) : nil ≠ chr c := by simp [nil]
@[simp] theorem nil_ne_str (l : List Ch) : nil ≠ str l := by simp [nil]
@[simp] theorem nil_ne_cons (a b : Obj) : nil ≠ cons a b := by simp [nil]
@[simp] theorem num_ne_nil (r i : ℚ) : num r i ≠ nil := by simp [nil]
@[simp] theorem chr_ne_nil (c : Ch) : chr c ≠ nil := by simp [nil]
@[simp] theorem str_ne_nil (l : List Ch) : str l ≠ nil := by simp [nil]
@[simp] theorem cons_ne_nil (a b : Obj) : cons a b ≠ nil := by simp [nil]

/-! ### Booleans -/

@[simp] theorem tt_ne_nil : tt ≠ nil := by simp [tt, nil]
@[simp] theorem nil_ne_tt : nil ≠ tt := by simp [tt, nil]
@[simp] theorem b2o_eq_nil (p : Prop) : b2o p = nil ↔ ¬ p := by
  unfold b2o; split_ifs <;> simp [*]
@[simp] theorem b2o_eq_tt (p : Prop) : b2o p = tt ↔ p := by
  unfold b2o; split_ifs <;> simp [*]
@[simp] theorem ifo_eq (a b c : Obj) : ifo a b c = if a = nil then c else b := by
  unfold ifo; split_ifs <;> rfl
@[simp] theorem ite_eq_nil (p : Prop) [Decidable p] (x y : Obj) :
    (if p then x else y) = nil ↔ (p ∧ x = nil) ∨ (¬ p ∧ y = nil) := by
  split_ifs <;> simp [*]
@[simp] theorem b2o_true : b2o True = tt := by simp [b2o]
@[simp] theorem b2o_false : b2o False = nil := by simp [b2o]

/-! ### Numerals, characters and strings of the axioms -/

theorem B0_num (q : ℚ) : M.B0 (num q 0) = num (q + q) 0 := by
  simp [Sig.B0]
theorem B1_num (q : ℚ) : M.B1 (num q 0) = num (1 + (q + q)) 0 := by
  simp [Sig.B1]

theorem codeChar_num (n : ℕ) (h : n < 256) : codeChar (num (n : ℚ) 0) = Fin.ofNat 256 n := by
  have h1 : isInt (num (n : ℚ) 0) := by simp; exact ⟨n, by simp⟩
  have h2 : (n : ℚ) < 256 := by exact_mod_cast h
  simp [codeChar, h1, h2]

theorem codeChar_zero : codeChar (num 0 0) = 0 := by
  simpa using codeChar_num 0 (by norm_num)

theorem codeChar_of_not (x : Obj) (h : ¬ (isInt x ∧ 0 ≤ re x ∧ re x < 256)) :
    codeChar x = 0 := by
  unfold codeChar; rw [if_neg h]

theorem CODE_CHAR_num (q : ℚ) (n : ℕ) (hq : q = n) (hn : n < 256) :
    M.CODE_CHAR (num q 0) = chr (Fin.ofNat 256 n) := by
  subst hq; simp [codeChar_num n hn]

@[simp] theorem chars_cons_chr (c : Ch) (t : Obj) : chars (cons (chr c) t) = c :: chars t := by
  simp [chars]
@[simp] theorem chars_nil : chars nil = [] := by simp [chars, nil]

theorem coerce_qSTRING (a : Obj) : coerce a qSTRING = str (chars a) := by
  simp [coerce, qSTRING, qLIST]
theorem M_STR (a : Obj) : M.STR a = str (chars a) := coerce_qSTRING a

theorem coerce_str_qLIST (l : List Ch) : coerce (str l) qLIST = ofList (l.map chr) := by
  simp [coerce]
theorem coerce_qLIST_of_not (a : Obj) (h : ¬ isStr a) : coerce a qLIST = nil := by
  cases a <;> simp [coerce] at h ⊢

theorem chars_ofList (l : List Ch) : chars (ofList (l.map chr)) = l := by
  induction l with
  | nil => simp [ofList]
  | cons c l ih => simp [ofList, ih]

theorem charListp_ofList (l : List Ch) : charListp (ofList (l.map chr)) := by
  induction l with
  | nil => simp [ofList, charListp, nil]
  | cons c l ih => simp [ofList, charListp, ih]

theorem ofList_chars (a : Obj) (h : charListp a) : ofList ((chars a).map chr) = a := by
  induction a with
  | cons x t _ iht =>
    simp only [charListp] at h
    cases x <;> simp at h
    simp [ofList, iht h]
  | sym p ps n => simp only [charListp] at h; rw [h]; simp [ofList]
  | _ => simp [charListp] at h

theorem chars_makeCharList (a : Obj) : chars (makeCharList a) = chars a := by
  induction a with
  | cons x t _ iht => cases x <;> simp [makeCharList, chars, iht]
  | _ => simp [makeCharList, chars]

theorem len_ofList (l : List Ch) : len (ofList (l.map chr)) = l.length := by
  induction l with
  | nil => simp [ofList, len, nil]
  | cons c l ih => simp [ofList, len, ih]; omega

theorem countQ_int (z : ℤ) : (countQ (z : ℚ) : ℚ) = |(z : ℚ)| := by
  simp [countQ, Nat.cast_natAbs]

theorem countQ_nonint (r : ℚ) (h : ∀ x : ℤ, ¬ (x : ℚ) = r) :
    (countQ r : ℚ) = |(r.num : ℚ)| + r.den := by
  have hd : r.den ≠ 1 := fun hd => h r.num (Rat.coe_int_num_of_den_eq_one hd)
  simp [countQ, hd, Nat.cast_natAbs]

/-- The number 256 of Axioms 49, 52 and 79. -/
theorem M_256 : M.B0 (M.B0 (M.B0 (M.B0 (M.B0 (M.B0 (M.B0 (M.B0 M.ONE))))))) = num 256 0 := by
  simp only [M_ONE, B0_num]; norm_num
theorem M_256' : M.B0 (M.B0 (M.B0 (M.B0 (M.B0 (M.B0 (M.B0 (M.B0 (num 1 0)))))))) = num 256 0 :=
  M_256

theorem M_c_dash : M.c_dash = chr 45 := by
  simp only [Sig.c_dash, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 45 (by norm_num) (by norm_num)
theorem M_c_2 : M.c_2 = chr 50 := by
  simp only [Sig.c_2, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 50 (by norm_num) (by norm_num)
theorem M_c_A : M.c_A = chr 65 := by
  simp only [Sig.c_A, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 65 (by norm_num) (by norm_num)
theorem M_c_C : M.c_C = chr 67 := by
  simp only [Sig.c_C, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 67 (by norm_num) (by norm_num)
theorem M_c_D : M.c_D = chr 68 := by
  simp only [Sig.c_D, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 68 (by norm_num) (by norm_num)
theorem M_c_E : M.c_E = chr 69 := by
  simp only [Sig.c_E, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 69 (by norm_num) (by norm_num)
theorem M_c_G : M.c_G = chr 71 := by
  simp only [Sig.c_G, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 71 (by norm_num) (by norm_num)
theorem M_c_H : M.c_H = chr 72 := by
  simp only [Sig.c_H, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 72 (by norm_num) (by norm_num)
theorem M_c_I : M.c_I = chr 73 := by
  simp only [Sig.c_I, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 73 (by norm_num) (by norm_num)
theorem M_c_K : M.c_K = chr 75 := by
  simp only [Sig.c_K, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 75 (by norm_num) (by norm_num)
theorem M_c_L : M.c_L = chr 76 := by
  simp only [Sig.c_L, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 76 (by norm_num) (by norm_num)
theorem M_c_N : M.c_N = chr 78 := by
  simp only [Sig.c_N, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 78 (by norm_num) (by norm_num)
theorem M_c_O : M.c_O = chr 79 := by
  simp only [Sig.c_O, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 79 (by norm_num) (by norm_num)
theorem M_c_P : M.c_P = chr 80 := by
  simp only [Sig.c_P, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 80 (by norm_num) (by norm_num)
theorem M_c_R : M.c_R = chr 82 := by
  simp only [Sig.c_R, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 82 (by norm_num) (by norm_num)
theorem M_c_S : M.c_S = chr 83 := by
  simp only [Sig.c_S, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 83 (by norm_num) (by norm_num)
theorem M_c_T : M.c_T = chr 84 := by
  simp only [Sig.c_T, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 84 (by norm_num) (by norm_num)
theorem M_c_U : M.c_U = chr 85 := by
  simp only [Sig.c_U, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 85 (by norm_num) (by norm_num)
theorem M_c_W : M.c_W = chr 87 := by
  simp only [Sig.c_W, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 87 (by norm_num) (by norm_num)
theorem M_c_Y : M.c_Y = chr 89 := by
  simp only [Sig.c_Y, M_ONE, B0_num, B1_num]
  exact CODE_CHAR_num _ 89 (by norm_num) (by norm_num)
theorem M_s_WITNESS : M.s_WITNESS = str [87, 73, 84, 78, 69, 83, 83] := by
  simp only [Sig.s_WITNESS, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_KEYWORD : M.s_KEYWORD = str [75, 69, 89, 87, 79, 82, 68] := by
  simp only [Sig.s_KEYWORD, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_LISP : M.s_LISP = str [76, 73, 83, 80] := by
  simp only [Sig.s_LISP, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_ACL2 : M.s_ACL2 = str [65, 67, 76, 50] := by
  simp only [Sig.s_ACL2, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_ACL2_OUTPUT_CHANNEL : M.s_ACL2_OUTPUT_CHANNEL = str [65, 67, 76, 50, 45, 79, 85, 84, 80, 85, 84, 45, 67, 72, 65, 78, 78, 69, 76] := by
  simp only [Sig.s_ACL2_OUTPUT_CHANNEL, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_ACL2_INPUT_CHANNEL : M.s_ACL2_INPUT_CHANNEL = str [65, 67, 76, 50, 45, 73, 78, 80, 85, 84, 45, 67, 72, 65, 78, 78, 69, 76] := by
  simp only [Sig.s_ACL2_INPUT_CHANNEL, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_ACL2_PC : M.s_ACL2_PC = str [65, 67, 76, 50, 45, 80, 67] := by
  simp only [Sig.s_ACL2_PC, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_ACL2_USER : M.s_ACL2_USER = str [65, 67, 76, 50, 45, 85, 83, 69, 82] := by
  simp only [Sig.s_ACL2_USER, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_NIL : M.s_NIL = str [78, 73, 76] := by
  simp only [Sig.s_NIL, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_STRING : M.s_STRING = str [83, 84, 82, 73, 78, 71] := by
  simp only [Sig.s_STRING, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_T : M.s_T = str [84] := by
  simp only [Sig.s_T, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_LIST : M.s_LIST = str [76, 73, 83, 84] := by
  simp only [Sig.s_LIST, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]
theorem M_s_empty : M.s_empty = str [] := by
  simp only [Sig.s_empty, M_STR, M_CONS, M_NIL, chars_cons_chr, chars_nil,
    M_c_dash, M_c_2, M_c_A, M_c_C, M_c_D, M_c_E, M_c_G, M_c_H, M_c_I, M_c_K, M_c_L, M_c_N, M_c_O, M_c_P, M_c_R, M_c_S, M_c_T, M_c_U, M_c_W, M_c_Y]

theorem M_T : M.T = tt := by
  simp only [Sig.T, M_s_T]; rfl
theorem M_Q_LIST : M.Q_LIST = qLIST := by
  simp only [Sig.Q_LIST, M_s_LIST]; rfl

/-- Unfold the definitions of `acl2.mm0` down to the functions of the model, then simplify. -/
macro "acl2" : tactic => `(tactic|
  (try simp only [Sig.holds, Sig.ne, Sig.an, Sig.or, Sig.iff, Sig.ex, Sig.sb, Sig.feq,
     Sig.exf, Sig.fal, Sig.AND, Sig.OR, Sig.NOT, Sig.IMPLIES, Sig.IFF, Sig.BOOLEANP,
     Sig.ACL2_NUMBERP, Sig.FIX, Sig.ATOM, Sig.LENGTH, Sig.INTEGER_ABS]
   try simp only [M_T, M_Q_LIST, M_256, M_256', M_s_WITNESS, M_s_KEYWORD, M_s_LISP, M_s_ACL2, M_s_ACL2_OUTPUT_CHANNEL, M_s_ACL2_INPUT_CHANNEL, M_s_ACL2_PC, M_s_ACL2_USER, M_s_NIL, M_s_STRING, M_s_T, M_s_LIST, M_s_empty]
   try dsimp only [M]
   intros
   try simp +contextual at *))

/-- `acl2` after a case split on the first object. -/
macro "acl2₁" : tactic =>
  `(tactic| (intro a; cases a <;> acl2 <;> (try split_ifs) <;> (try simp_all)))
set_option maxHeartbeats 4000000 in
/-- Every axiom of `acl2.mm0` is true in the model. -/
theorem M_axioms : Axioms M := by
  constructor
  case itru => trivial
  case ax_7 => intro a b c; acl2; simp_all
  case ax_12 => acl2; subst_vars; assumption
  case BINARY_PLUSeq | BINARY_STAReq | UNARY_SLASHeq | LTeq | COMPLEX_RATIONALPeq | COERCEeq
      | INTERN_IN_PACKAGE_OF_SYMBOLeq | MEMBER_SYMBOL_NAMEeq | E0_ORD_LTeq =>
    dsimp only [M]; intros; subst_vars; rfl
  case COMPLEX_RATIONALP_RATIONALP | RATIONALP_COMPLEX_RATIONALP | INTEGERP_RATIONALP
      | ACL2_NUMBERP_CHARACTERP | ACL2_NUMBERP_CONSP | ACL2_NUMBERP_STRINGP | ACL2_NUMBERP_SYMBOLP
      | CHARACTERP_ACL2_NUMBERP | CHARACTERP_CONSP | CHARACTERP_STRINGP | CHARACTERP_SYMBOLP
      | CONSP_ACL2_NUMBERP | CONSP_CHARACTERP | CONSP_STRINGP | CONSP_SYMBOLP
      | STRINGP_ACL2_NUMBERP | STRINGP_CHARACTERP | STRINGP_CONSP | STRINGP_SYMBOLP
      | SYMBOLP_ACL2_NUMBERP | SYMBOLP_CHARACTERP | SYMBOLP_CONSP | SYMBOLP_STRINGP
      | CONS_CAR_CDR | CAR_completion | CDR_completion
      | IMAGPART_completion | REALPART_completion | CHAR_CODE_completion =>
    acl2₁
  case PLUS_0 | STAR_1 | MINUS_completion | COMPLEX_REALPART_IMAGPART | ACL2_NUMBERP_SLASH =>
    acl2₁
  case PLUS_assoc | PLUS_comm | STAR_assoc | STAR_comm | STAR_PLUS =>
    acl2; constructor <;> ring
  case IMAGPART_ne_0 => intro a; cases a <;> acl2; exact fun h h' => h h'.symm
  case STAR_SLASH =>
    intro a; cases a <;> acl2
    rename_i r i
    intro h
    have hN : r ^ 2 + i ^ 2 ≠ 0 := by
      intro h0
      have hr : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg i]
      have hi : i = 0 := by nlinarith [sq_nonneg r, sq_nonneg i]
      exact h hr hi
    constructor <;> field_simp <;> ring
  case LT_PLUS =>
    acl2; simp only [lt]; rename_i a b
    have : re a + -re b = 0 ↔ re a = re b := by constructor <;> intro h <;> linarith
    simp [this]
  case LT_irrefl_0 => acl2; simp [lt]
  case LT_trichotomy =>
    intro a; cases a <;> acl2 <;> simp [lt]
    intro h1 h2 h3
    rcases h1.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, lt_of_le_of_ne (h2 h.symm) (h3 h)⟩
  case LT_asym =>
    acl2; simp [lt]
    rintro (h | ⟨h1, h2⟩) <;> constructor <;> intros <;> linarith
  case LT_0_PLUS =>
    acl2; simp [lt]
    rintro (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩) <;>
      first | (left; linarith) | (right; constructor <;> linarith)
  case LT_0_STAR =>
    intro a b; cases a <;> cases b <;> acl2 <;> simp [lt]
    intro _ _ h1 h2; exact mul_pos h1 h2
  case INTEGERP_DENOMINATOR =>
    intro a; cases a <;> acl2 <;> simp [denominator]
    exact fun _ => ⟨_, Int.cast_natCast _⟩
  case INTEGERP_NUMERATOR =>
    intro a; cases a <;> acl2 <;> simp [numerator]
  case LT_0_DENOMINATOR =>
    intro a; cases a <;> acl2 <;> simp [denominator, lt]
    exact fun _ => Rat.den_pos _
  case NUMERATOR_DENOMINATOR =>
    intro a; cases a <;> acl2 <;> simp [denominator, numerator]
    rename_i r i
    intro _
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have : (↑r.den / ↑r.den ^ 2 : ℚ) = 1 / r.den := by field_simp
    rw [this, mul_one_div, Rat.num_div_den]
  case square_nonneg =>
    intro a; cases a <;> acl2 <;> simp [lt]
    exact fun _ => mul_self_nonneg _
  case INTEGERP_PLUS =>
    intro a b; cases a <;> cases b <;> acl2
    rintro _ x rfl _ y rfl; exact ⟨x + y, by push_cast; ring⟩
  case INTEGERP_STAR =>
    intro a b; cases a <;> cases b <;> acl2
    rintro _ x rfl _ y rfl; exact ⟨x * y, by push_cast; ring⟩
  case INTEGERP_MINUS =>
    intro a; cases a <;> acl2
    rintro _ x rfl; exact ⟨-x, by push_cast; ring⟩
  case INTEGERP_PLUS_1 =>
    intro a; cases a <;> acl2
    rintro _ x rfl; exact ⟨x + 1, by push_cast; ring⟩
  case INTEGERP_PLUS_m1 =>
    intro a; cases a <;> acl2
    rintro _ x rfl; exact ⟨x - 1, by push_cast; ring⟩
  case INTEGERP_discrete =>
    intro a; cases a <;> acl2 <;> simp [lt]
    rintro _ x rfl h
    have h' : (0 : ℤ) < x := by exact_mod_cast h
    have : (1 : ℤ) ≤ x := by omega
    exact_mod_cast this
  case lowest_terms =>
    intro n x r q; cases n <;> cases x <;> acl2 <;> simp [lt, numerator, denominator]
    rename_i X _
    rintro - x rfl - hr hq hpos hnum - hden -
    obtain ⟨-, zr, hzr⟩ := hr
    obtain ⟨-, zq, hzq⟩ := hq
    rw [← hzr] at hnum; rw [← hzq] at hden
    have h1 : X.num = x * zr := by exact_mod_cast hnum
    have h2 : (X.den : ℤ) = x * zq := by exact_mod_cast hden
    have hx : 0 < x := by exact_mod_cast hpos
    have d1 : x.natAbs ∣ X.num.natAbs := by rw [h1, Int.natAbs_mul]; exact Dvd.intro _ rfl
    have d2 : x.natAbs ∣ X.den := by
      have := congrArg Int.natAbs h2
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
      rw [this]; exact Dvd.intro _ rfl
    have h3 : x.natAbs = 1 := Nat.dvd_one.1 (X.reduced ▸ Nat.dvd_gcd d1 d2)
    have : x = 1 := by omega
    exact_mod_cast this
  case CHAR_CODE_nonneg | CHAR_CODE_lt_256 | SLASH_completion | DENOMINATOR_completion
      | NUMERATOR_completion =>
    intro a; cases a <;> acl2 <;> (try simp [lt, denominator, numerator])
  case INTEGERP_CHAR_CODE =>
    intro a; cases a <;> acl2
    rename_i c; exact ⟨c.val, by simp⟩
  case CODE_CHAR_CHAR_CODE =>
    intro a; cases a <;> acl2
    rename_i c; rw [codeChar_num _ c.isLt]; simp
  case CODE_CHAR_completion =>
    intro a; cases a <;> acl2 <;> (try simp [lt]) <;> rw [codeChar_zero]
    · intro h
      refine codeChar_of_not _ ?_
      rintro ⟨hi, h0, h1⟩
      simp only [isInt_num, re_num] at hi h0 h1
      obtain ⟨hi, z, hz⟩ := hi
      linarith [h hi z hz h0]
    all_goals exact codeChar_of_not _ (by simp)
  case CHAR_CODE_CODE_CHAR =>
    intro a; cases a <;> acl2 <;> (try simp [lt])
    rintro - x rfl h0 h1
    have hx : 0 ≤ x := by exact_mod_cast h0
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    have hn : n < 256 := by exact_mod_cast h1
    have := codeChar_num n hn
    simp only [Int.cast_natCast] at this ⊢
    rw [this]; simp [Nat.mod_eq_of_lt hn]
  case COMPLEX_def | REALPART_COMPLEX | IMAGPART_COMPLEX | PLUS_completion | STAR_completion
      | COMPLEX_completion | LT_completion =>
    intro a b; cases a <;> cases b <;> acl2 <;> (try simp [lt]) <;> (try split_ifs) <;>
      (try simp_all)
  all_goals try (acl2; done)
  all_goals try (acl2; tauto; done)
  case CHARACTER_LISTP_def | MAKE_CHARACTER_LIST_def | LEN_def
      | STRINGP_SYMBOL_NAME | STRINGP_SYMBOL_PACKAGE_NAME | SYMBOL_NAME_completion
      | SYMBOL_PACKAGE_NAME_completion | ACL2_COUNT_nonneg =>
    intro a; cases a <;> acl2 <;>
      (try simp [charListp, makeCharList, len, symName, symPkg, lt]) <;>
      (try split_ifs) <;> (try simp_all [codeChar_zero])
  case E0_ORDINALP_def =>
    intro a; cases a <;> acl2 <;> (try simp [ordp, lt]) <;>
      (try split_ifs) <;> (try simp_all)
  case MEMBER_SYMBOL_NAME_def =>
    intro a b; cases b <;> acl2 <;> simp [memberSymbolName]
  case STRINGP_COERCE => acl2; simp [coerce_qSTRING]
  case SYMBOLP_INTERN | INTERN_SYMBOL_NAME | SYMBOL_NAME_INTERN | INTERN_ACL2_INPUT_CHANNEL
      | INTERN_ACL2_OUTPUT_CHANNEL | INTERN_ACL2 | INTERN_KEYWORD | INTERN_LISP | INTERN_completion =>
    intro a b; cases a <;> cases b <;> acl2 <;> (try simp [intern, symName, symPkg]) <;>
      (try (rintro rfl rfl; exact ⟨rfl, rfl⟩))
  case COERCE_STRING_LIST =>
    acl2; rename_i a; intro h; rw [coerce_qSTRING, coerce_str_qLIST, ofList_chars a h]
  case COERCE_LIST_STRING =>
    intro a; cases a <;> acl2
    rw [coerce_str_qLIST, coerce_qSTRING, chars_ofList]
  case CHARACTER_LISTP_COERCE =>
    intro a; cases a <;> acl2 <;> simp [coerce, charListp_ofList, charListp]
  case COERCE_completion =>
    acl2; rename_i a b
    by_cases hb : b = qLIST
    · subst hb
      by_cases ha : isStr a
      · simp [ha]
      · simp [ha, coerce_qLIST_of_not a ha]
    · have h1 : coerce a b = str (chars a) := by simp [coerce, hb]
      rw [h1]; simp [hb, coerce_qSTRING, chars_makeCharList]
  case E0_ORD_LT_def =>
    intro a b; cases a <;> cases b <;> acl2 <;> (try simp [olt, lt]) <;>
      (try split_ifs) <;> (try simp_all)
  case ACL2_COUNT_def =>
    intro a; cases a <;> acl2 <;> (try simp [count, lt, numerator, denominator])
    · rename_i r i
      by_cases hi : i = 0
      · subst hi
        by_cases hz : ∃ x : ℤ, (x : ℚ) = r
        · obtain ⟨z, rfl⟩ := hz
          simp [countQ_int]
          split_ifs with h <;> simp [abs_of_neg, *] <;> linarith
        · have hz : ∀ x : ℤ, ¬ (x : ℚ) = r := fun x hx => hz ⟨x, hx⟩
          simp [hz, countQ_nonint r hz]
          split_ifs with h <;> simp [abs_of_neg, *] <;> linarith
      · simp [hi]
    · rw [coerce_str_qLIST, len_ofList]
  case ord_ind => acl2; exact ord_induction _ (by assumption) _ (by assumption)
  case wfrec_ax =>
    acl2
    rename_i m b g x y hm hg
    show wfrec m b x = b g x
    rw [wfrec_eq]
    have : g = fun y => if mlt m y x then wfrec m b y else nil := by
      funext y; rw [hg y]; simp [mlt, oltp, hm]
    rw [this]

/-- The model does not make everything true: `F.` is false in it. So no proof
from the axioms of `acl2.mm0`, by rules that keep truth in a model, ends in `F.`. -/
theorem M_consistent : ¬ M.valid M.fal := by
  simp [Sig.fal]

/-- There is a structure in which every axiom is true and `F.` is not. -/
theorem acl2_has_model : ∃ S : Sig, Axioms S ∧ ¬ S.valid S.fal :=
  ⟨M, M_axioms, M_consistent⟩

end Model
end ACL2
