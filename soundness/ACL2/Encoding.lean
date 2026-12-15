/-
How Provable Lisp's typed values become ACL2 objects, and that no two values
of one type become the same object.

A user's theorem `(= a b)` is stated in the logic as `(EQUAL a' b')`, where
`a'` and `b'` are the objects for `a` and `b`. If two different values had
one object, a false equation would be provable. `enc_injective` says this
cannot happen, as long as the constructors of each type have different names.

This follows `ctor_term`, `tag` and `shape` in `src/provable/src/logic.rs`.
It is about that design: nothing here reads the Rust code. `logic.rs` checks
the hypothesis (different names give different tags) when it meets a type.
-/
import ACL2.Sound

noncomputable section
open Classical

namespace ACL2
namespace Encoding
open Model Model.Obj

/-- A field's type. `any` is a type variable: every object is a value of it.
`data t` is a datatype, by its name `t` (one name per instance, as
`(List Nat)` and `(List Bool)` are two types in the logic). -/
inductive Ty (T : Type) where
  | nat | int | bool | str | any
  | data (t : T)

structure Ctor (T : Type) where
  name : List Ch
  fields : List (Ty T)

/-- The constructors of each datatype. -/
abbrev Decls (T : Type) := T → List (Ctor T)

mutual
  /-- A value. A constructor is its position in its type's list. -/
  inductive Val where
    | nat (n : ℕ)
    | int (z : ℤ)
    | bool (b : Bool)
    | str (s : List Ch)
    | any (o : Obj)
    | ctor (i : ℕ) (args : Vals)
  inductive Vals where
    | nil
    | cons (v : Val) (vs : Vals)
end

variable {T : Type} (D : Decls T)

mutual
  /-- `v` is a value of the type. -/
  def wt : Val → Ty T → Prop
    | .nat _, .nat => True
    | .int _, .int => True
    | .bool _, .bool => True
    | .str _, .str => True
    | .any _, .any => True
    | .ctor i args, .data t => ∃ c, (D t)[i]? = some c ∧ wts args c.fields
    | _, _ => False
  def wts : Vals → List (Ty T) → Prop
    | .nil, [] => True
    | .cons v vs, τ :: τs => wt v τ ∧ wts vs τs
    | _, _ => False
end

/-- The tag of a constructor: the symbol `ACL2::K-name`. -/
def tag (name : List Ch) : Obj := sym 65 [67, 76, 50] (75 :: 45 :: name)

/-- The tag is what `logic.rs` builds: `"K-name"` interned in the package of
`ACL2::WITNESS`. -/
theorem tag_eq_intern (name : List Ch) :
    tag name = M.INTERN_IN_PACKAGE_OF_SYMBOL (str (75 :: 45 :: name)) M.W_ACL2 := rfl

/-- Fields without a tag: `(a1 a2 .. . an)`, the last field as the tail. -/
def chain : List Obj → Obj
  | [] => nil
  | [a] => a
  | a :: b :: l => cons a (chain (b :: l))

/-- A type with two constructors, one of them without fields, has no tags:
`NIL` and the conses of the other's fields (`Shape::NilCons`). -/
def nilCons (cs : List (Ctor T)) : Bool :=
  cs.length == 2 && (cs.filter (·.fields.isEmpty)).length == 1

/-- A constructor applied to the objects of its fields. -/
def layout (nc : Bool) (name : List Ch) (xs : List Obj) : Obj :=
  if nc then
    match xs with
    | [] => nil
    | [a] => cons a nil
    | xs => chain xs
  else
    match xs with
    | [] => tag name
    | xs => cons (tag name) (ofList xs)

mutual
  /-- The object of a value at a type. -/
  def enc : Val → Ty T → Obj
    | .nat n, _ => num n 0
    | .int z, _ => num z 0
    | .bool b, _ => if b then tt else nil
    | .str s, _ => str s
    | .any o, _ => o
    | .ctor i args, .data t =>
      match (D t)[i]? with
      | some c => layout (nilCons (D t)) c.name (encs args c.fields)
      | none => nil
    | .ctor _ _, _ => nil
  def encs : Vals → List (Ty T) → List Obj
    | .cons v vs, τ :: τs => enc v τ :: encs vs τs
    | _, _ => []
end

/-! ### The layout -/

theorem ofList_injective : ∀ xs ys : List Obj, ofList xs = ofList ys → xs = ys
  | [], [] => fun _ => rfl
  | [], _ :: _ => by simp [ofList]
  | _ :: _, [] => by simp [ofList]
  | a :: xs, b :: ys => by
    simp only [ofList, cons.injEq]
    rintro ⟨rfl, h⟩
    rw [ofList_injective xs ys h]

theorem chain_injective : ∀ xs ys : List Obj, xs.length = ys.length →
    chain xs = chain ys → xs = ys
  | [], [] => fun _ _ => rfl
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | [a], [b] => by simp [chain]
  | [_], _ :: _ :: _ => by simp
  | _ :: _ :: _, [_] => by simp
  | a :: a' :: xs, b :: b' :: ys => by
    intro hl
    simp only [chain, cons.injEq]
    rintro ⟨rfl, h⟩
    rw [chain_injective (a' :: xs) (b' :: ys) (by simpa using hl) h]

theorem chain_isCons (a b : Obj) (l : List Obj) : isCons (chain (a :: b :: l)) := by
  simp [chain]

/-- One constructor, as many fields: the same fields. -/
theorem layout_same (nc : Bool) (n : List Ch) (xs ys : List Obj)
    (hl : xs.length = ys.length) (h : layout nc n xs = layout nc n ys) : xs = ys := by
  cases nc
  · match xs, ys, hl with
    | [], [], _ => rfl
    | a :: xs, b :: ys, _ =>
      simp only [layout, Bool.false_eq_true, if_false, cons.injEq, true_and] at h
      exact ofList_injective _ _ h
  · match xs, ys, hl with
    | [], [], _ => rfl
    | [a], [b], _ => simpa [layout] using h
    | a :: a' :: xs, b :: b' :: ys, hl =>
      simp only [layout, if_true] at h
      exact chain_injective _ _ hl h

/-- With tags, the object says which constructor made it. -/
theorem layout_tagged (n m : List Ch) (xs ys : List Obj)
    (h : layout false n xs = layout false m ys) : n = m := by
  cases xs <;> cases ys <;> simp [layout, tag] at h <;> simp [h]

/-- Without tags, the object says whether its constructor has fields. -/
theorem layout_nilCons (n m : List Ch) (xs ys : List Obj)
    (h : layout true n xs = layout true m ys) : xs = [] ↔ ys = [] := by
  have key : ∀ (k : List Ch) (zs : List Obj), layout true k zs = nil ↔ zs = [] := by
    intro k zs
    match zs with
    | [] => simp [layout]
    | [a] => simp [layout]
    | a :: b :: l => simp [layout, chain]
  rw [← key n xs, ← key m ys, h]

/-! ### Values -/

theorem encs_length : ∀ (vs : Vals) (τs : List (Ty T)), wts D vs τs →
    (encs D vs τs).length = τs.length
  | .nil, [] => by simp [encs]
  | .nil, _ :: _ => by simp [wts]
  | .cons _ _, [] => by simp [wts]
  | .cons v vs, τ :: τs => by
    intro h
    simp only [wts] at h
    simp [encs, encs_length vs τs h.2]

/-- In a type without tags, the two constructors differ in having fields. -/
theorem nilCons_index {cs : List (Ctor T)} (hn : nilCons cs = true) {i j : ℕ} {ci cj : Ctor T}
    (hi : cs[i]? = some ci) (hj : cs[j]? = some cj)
    (h : ci.fields = [] ↔ cj.fields = []) : i = j := by
  match cs with
  | [c0, c1] =>
    have hi' : i = 0 ∨ i = 1 := by
      rcases i with _ | _ | i <;> simp at hi ⊢
    have hj' : j = 0 ∨ j = 1 := by
      rcases j with _ | _ | j <;> simp at hj ⊢
    simp only [nilCons, List.length_cons, List.length_nil, List.filter_cons, List.filter_nil,
      List.isEmpty_iff] at hn
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp at hi hj <;>
      subst hi hj <;> first | rfl | (exfalso; by_cases h0 : c0.fields = [] <;>
        by_cases h1 : c1.fields = [] <;> simp_all)
  | [] | [_] | _ :: _ :: _ :: _ => simp [nilCons] at hn

/-- The names of each type's constructors are different. `logic.rs` checks
this for every type it meets. -/
def DistinctNames : Prop := ∀ t, ((D t).map (·.name)).Nodup

variable {D}

mutual
  /-- Two values of one type with one object are one value. -/
  theorem enc_injective (hD : DistinctNames D) : ∀ (v w : Val) (τ : Ty T),
      wt D v τ → wt D w τ → enc D v τ = enc D w τ → v = w
    | .nat n, .nat m, τ => by cases τ <;> simp [wt, enc]
    | .int n, .int m, τ => by cases τ <;> simp [wt, enc]
    | .bool a, .bool b, τ => by cases τ <;> cases a <;> cases b <;> simp [wt, enc]
    | .str s, .str r, τ => by cases τ <;> simp [wt, enc]
    | .any o, .any p, τ => by cases τ <;> simp [wt, enc]
    | .ctor i a, .ctor j b, τ => by
      cases τ with
      | nat | int | bool | str | any => simp [wt]
      | data t =>
        rintro ⟨ci, hi, ha⟩ ⟨cj, hj, hb⟩ h
        simp only [enc, hi, hj] at h
        have hij : i = j := by
          by_cases hn : nilCons (D t) = true
          · rw [hn] at h
            have := layout_nilCons _ _ _ _ h
            refine nilCons_index hn hi hj ?_
            rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff,
              ← encs_length D a _ ha, ← encs_length D b _ hb,
              List.length_eq_zero_iff, List.length_eq_zero_iff]
            exact this
          · rw [Bool.not_eq_true] at hn
            rw [hn] at h
            have hname := layout_tagged _ _ _ _ h
            have hnd := hD t
            have h1 : ((D t).map (·.name))[i]? = some ci.name := by simp [hi]
            have h2 : ((D t).map (·.name))[j]? = some ci.name := by simp [hj, hname]
            exact (List.nodup_iff_getElem?_ne_getElem?.1 hnd |> fun H => by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
              · have hjl : j < ((D t).map (·.name)).length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (by omega)] at h2
                  exact absurd h2 (by simp)
                exact H i j hlt hjl (by rw [h1, h2])
              · have hil : i < ((D t).map (·.name)).length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (by omega)] at h1
                  exact absurd h1 (by simp)
                exact H j i hlt hil (by rw [h1, h2]))
        subst hij
        rw [hi] at hj
        cases hj
        have hl : (encs D a ci.fields).length = (encs D b ci.fields).length := by
          rw [encs_length D a _ ha, encs_length D b _ hb]
        have := layout_same _ _ _ _ hl h
        rw [encs_injective hD a b ci.fields ha hb this]
    | .nat _, .int _, τ | .nat _, .bool _, τ | .nat _, .str _, τ | .nat _, .any _, τ
    | .nat _, .ctor _ _, τ
    | .int _, .nat _, τ | .int _, .bool _, τ | .int _, .str _, τ | .int _, .any _, τ
    | .int _, .ctor _ _, τ
    | .bool _, .nat _, τ | .bool _, .int _, τ | .bool _, .str _, τ | .bool _, .any _, τ
    | .bool _, .ctor _ _, τ
    | .str _, .nat _, τ | .str _, .int _, τ | .str _, .bool _, τ | .str _, .any _, τ
    | .str _, .ctor _ _, τ
    | .any _, .nat _, τ | .any _, .int _, τ | .any _, .bool _, τ | .any _, .str _, τ
    | .any _, .ctor _ _, τ
    | .ctor _ _, .nat _, τ | .ctor _ _, .int _, τ | .ctor _ _, .bool _, τ
    | .ctor _ _, .str _, τ | .ctor _ _, .any _, τ => by
      cases τ <;> simp [wt]
  theorem encs_injective (hD : DistinctNames D) : ∀ (vs ws : Vals) (τs : List (Ty T)),
      wts D vs τs → wts D ws τs → encs D vs τs = encs D ws τs → vs = ws
    | .nil, .nil, _ => fun _ _ _ => rfl
    | .nil, .cons _ _, τs => by cases τs <;> simp [wts]
    | .cons _ _, .nil, τs => by cases τs <;> simp [wts]
    | .cons _ _, .cons _ _, [] => by simp [wts]
    | .cons v vs, .cons w ws, τ :: τs => by
      intro hv hw h
      simp only [wts] at hv hw
      simp only [encs, List.cons.injEq] at h
      rw [enc_injective hD v w τ hv.1 hw.1 h.1, encs_injective hD vs ws τs hv.2 hw.2 h.2]
end

end Encoding
end ACL2
