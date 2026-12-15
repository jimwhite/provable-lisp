/-
`E0-ORD-<` is well founded on the `E0-ORDINALP` objects.

An ordinal object is a natural number, or `(a . b)` standing for `ω^a + b`,
where `a` is not 0 and the first exponent of `b` is not above `a`. `ord` reads
an object as an ordinal of Lean's Mathlib; it is strictly monotone, so the
order of the objects is well founded because that of the ordinals is.
-/
import ACL2.Model

noncomputable section
open Classical Ordinal

namespace ACL2
namespace Model
open Obj

/-- The ordinal an object stands for. -/
def ord : Obj → Ordinal.{0}
  | cons a b => ω ^ ord a + ord b
  | x => ((re x).num.toNat : Ordinal)

theorem isRat_of_ordp_atom {x : Obj} (hx : ordp x) (hc : ¬ isCons x) :
    ∃ n : ℕ, x = num n 0 := by
  cases x with
  | num r i =>
    simp only [ordp, isInt, isRat, isNum, re, im, true_and] at hx
    obtain ⟨⟨rfl, z, hz⟩, h0⟩ := hx
    subst hz
    have h : 0 ≤ z := by exact_mod_cast h0
    have hz : ((z.toNat : ℤ) : ℚ) = z := by rw [Int.toNat_of_nonneg h]
    exact ⟨z.toNat, by rw [← hz, Int.cast_natCast]⟩
  | cons a b => simp [isCons] at hc
  | _ => simp [ordp, isInt, isRat, isNum] at hx

theorem ordp_nat (n : ℕ) : ordp (num n 0) := by
  simp [ordp, isInt, isRat, isNum, re, im]
  exact ⟨n, by simp⟩

theorem ord_nat (n : ℕ) : ord (num n 0) = n := by simp [ord, re]

/-- Two ordinal objects are equal, or one is below the other. -/
theorem olt_trichotomy : ∀ x y : Obj, ordp x → ordp y → olt x y ∨ x = y ∨ olt y x := by
  intro x
  induction x with
  | cons a b iha ihb =>
    intro y hx hy
    cases y with
    | cons c d =>
      simp only [ordp] at hx hy
      rcases iha c hx.1 hy.1 with h | h | h
      · left; simp [olt, isCons, car, h]
      · subst h
        rcases ihb d hx.2.2.1 hy.2.2.1 with h | h | h
        · left; simp [olt, isCons, car, cdr, h]
        · right; left; rw [h]
        · right; right; simp [olt, isCons, car, cdr, h]
      · right; right; simp [olt, isCons, car, h]
    | _ => right; right; simp [olt, isCons]
  | _ =>
    intro y hx hy
    by_cases hc : isCons y
    · left; simp [olt, hc]
    · obtain ⟨n, hn⟩ := isRat_of_ordp_atom hx (by simp [isCons])
      obtain ⟨m, rfl⟩ := isRat_of_ordp_atom hy hc
      rw [hn]
      rcases lt_trichotomy n m with h | h | h
      · left; simp [olt, rfix, isRat, isNum, im, re, h]
      · right; left; rw [h]
      · right; right; simp [olt, rfix, isRat, isNum, im, re, h]

theorem ord_ne_zero {x : Obj} (hx : ordp x) (h0 : x ≠ num 0 0) : ord x ≠ 0 := by
  by_cases hc : isCons x
  · cases x <;> simp [isCons] at hc
    simp only [ord]
    exact (lt_of_lt_of_le (opow_pos _ omega0_pos) (le_self_add)).ne'
  · obtain ⟨n, rfl⟩ := isRat_of_ordp_atom hx hc
    rw [ord_nat]
    have : n ≠ 0 := by rintro rfl; simp at h0
    exact_mod_cast this

theorem ord_atom_lt_omega {x : Obj} (hc : ¬ isCons x) : ord x < ω := by
  cases x <;> simp [isCons] at hc <;> simp [ord, natCast_lt_omega0]

/-- `ord` is strictly monotone on the ordinal objects. -/
theorem ord_lt_aux : ∀ x : Obj, ordp x →
    (∀ a b, x = cons a b → ord x < ω ^ (ord a + 1)) ∧
    (∀ y, ordp y → olt x y → ord x < ord y) ∧
    (∀ a b, x = cons a b → ∀ y, ordp y → olt a y → ord a < ord y) := by
  intro x
  induction x with
  | cons a b iha ihb =>
    intro hx
    have hx' := hx
    simp only [ordp] at hx'
    obtain ⟨ha, ha0, hb, hab⟩ := hx'
    have hA := iha ha
    have hB := ihb hb
    -- the tail is below the next power of ω
    have hbnd : ord b < ω ^ (ord a + 1) := by
      by_cases hc : isCons b
      · cases b with
        | cons a' b' =>
          have hle : ord a' ≤ ord a := by
            have hna : ¬ olt a a' := by simpa [isCons, car] using hab
            have ha' : ordp a' := by simp only [ordp] at hb; exact hb.1
            rcases olt_trichotomy a a' ha ha' with h | h | h
            · exact absurd h hna
            · rw [h]
            · exact (hB.2.2 a' b' rfl a ha h).le
          refine lt_of_lt_of_le (hB.1 a' b' rfl) ?_
          exact opow_le_opow_right omega0_pos (by gcongr)
        | _ => simp [isCons] at hc
      · refine lt_of_lt_of_le (ord_atom_lt_omega hc) ?_
        exact left_le_opow _ (by simp)
    have hL : ord (cons a b) < ω ^ (ord a + 1) := by
      simp only [ord]
      refine isPrincipal_add_omega0_opow _ ?_ hbnd
      exact (opow_lt_opow_iff_right one_lt_omega0).2 (by simp)
    refine ⟨fun _ _ _ => by simp_all, ?_, ?_⟩
    · intro y hy hlt
      cases y with
      | cons c d =>
        simp only [ordp] at hy
        simp only [olt, isCons, car, cdr, true_and] at hlt
        rcases hlt with h | ⟨rfl, h⟩
        · have hac := hA.2.1 c hy.1 h
          refine lt_of_lt_of_le hL ?_
          simp only [ord]
          refine le_trans ?_ le_self_add
          exact opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hac)
        · simp only [ord]
          exact (add_lt_add_iff_left _).2 (hB.2.1 d hy.2.2.1 h)
      | _ => simp [olt, isCons] at hlt
    · intro a' b' h y hy hlt
      cases h
      exact hA.2.1 y hy hlt
  | _ =>
    intro hx
    refine ⟨by simp, ?_, by simp⟩
    intro y hy hlt
    obtain ⟨n, hn⟩ := isRat_of_ordp_atom hx (by simp [isCons])
    by_cases hc : isCons y
    · cases y with
      | cons c d =>
        simp only [ordp] at hy
        rw [hn, ord_nat]
        simp only [ord]
        refine lt_of_lt_of_le (natCast_lt_omega0 n) (le_trans ?_ le_self_add)
        exact left_le_opow _ (pos_iff_ne_zero.2 (ord_ne_zero hy.1 hy.2.1))
      | _ => simp [isCons] at hc
    · obtain ⟨m, rfl⟩ := isRat_of_ordp_atom hy hc
      rw [hn] at hlt ⊢
      simp [olt, isCons, rfix, isRat, isNum, im, re] at hlt
      rw [ord_nat, ord_nat]
      exact_mod_cast hlt

theorem ord_lt {x y : Obj} (hx : ordp x) (hy : ordp y) (h : olt x y) : ord x < ord y :=
  (ord_lt_aux x hx).2.1 y hy h

/-- `E0-ORD-<` between ordinal objects. -/
def oltp (y x : Obj) : Prop := ordp y ∧ ordp x ∧ olt y x

theorem oltp_wf : WellFounded oltp :=
  Subrelation.wf (r := InvImage (· < ·) ord)
    (fun h => ord_lt h.1 h.2.1 h.2.2) (InvImage.wf ord Ordinal.lt_wf)

/-- Transfinite induction up to ε₀, for any property. -/
theorem ord_induction (p : Obj → Prop)
    (step : ∀ x, ordp x → (∀ y, ordp y → olt y x → p y) → p x) :
    ∀ x, ordp x → p x := by
  intro x
  induction x using oltp_wf.induction with
  | _ x ih => exact fun hx => step x hx (fun y hy hlt => ih y ⟨hy, hx, hlt⟩ hy)

end Model
end ACL2
