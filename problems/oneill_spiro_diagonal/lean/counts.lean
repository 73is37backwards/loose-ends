module

public import Mathlib.Tactic

/-! Incidence bounds used by the opposite-side shared-diagonal saturation argument. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A missing triple needs at least one conflict; excess beyond 1 pays for exceptions.
The input `cost` can count conflicts with multiplicity (unlike the given `w`). -/
theorem bad_triple_budget (T H : Finset α) (hHT : H ⊆ T) (w : α → ℕ)
    (sat : ∀ a ∈ T, a ∉ H → 1 ≤ w a) (cost : ℕ) (upper : ∑ a ∈ T, w a ≤ cost) :
    (T.filter (fun a => w a ≠ 1)).card + T.card ≤ cost + 2 * H.card := by
  classical
  have term (a) (ha : a ∈ T) :
      (if w a ≠ 1 then 1 else 0) + 1 ≤ w a + 2*(if a ∈ H then 1 else 0) := by
    by_cases h : a ∈ H <;> by_cases hw : w a = 1 <;> simp [h,hw]; try omega
    have := sat a ha h; omega
  have S := sum_le_sum term
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at S
  have one : (∑ a ∈ T, if a ∈ H then 1 else 0) = H.card :=
    (card_eq_sum_ite hHT).symm
  rw [one] at S
  simpa only [sum_boole, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using S.trans (Nat.add_le_add_right upper _)

omit [DecidableEq α] in
/-- Excess over one use per active chord. -/
theorem pair_usage (C : Finset α) (d : α → ℕ) :
    (∑ p ∈ C, (d p - 1)) + (C.filter (fun p => 0 < d p)).card = ∑ p ∈ C, d p := by
  classical
  have card : (C.filter (fun p => 0 < d p)).card = ∑ p ∈ C, (if 0 < d p then 1 else 0) := by simp
  rw [card, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => by split <;> omega

omit [DecidableEq α] in
/-- Charging all cycles to an exceptional pair costs at most one per exceptional pair,
plus the global excess. -/
theorem exceptional_charges (C K : Finset α) (hK : K ⊆ C) (d : α → ℕ) :
    (∑ p ∈ K, d p) ≤ K.card + ∑ p ∈ C, (d p - 1) := by
  classical
  calc
    _ ≤ ∑ p ∈ K, (1 + (d p - 1)) := sum_le_sum (by intros; omega)
    _ = _ := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hK (by intros; omega)) _

/-- Pure four-cell pigeonhole for two cuts with all sides large. -/
theorem four_cells (p q r s k : ℕ) (r0 : 2*k ≤ p+q) (r1 : 2*k ≤ r+s)
    (c0 : 2*k ≤ p+r) (c1 : 2*k ≤ q+s) : (k≤p ∧ k≤s) ∨ (k≤q ∧ k≤r) := by omega

/-- A formulation that does not count ordered copies of undirected chord pairs twice.
The last variable can be coded by either chord endpoint choice made by the model. -/
theorem mixed_two_step (C A U : Finset α) (hA : A ⊆ C) (hU : U ⊆ C) (tag : α → Bool)
    (aa : ∀ a∈A, tag a = true) (uu : ∀ u∈U, tag u = false)
    (R : α → α → Prop) [DecidableRel R] (k : ℕ)
    (many : ∀ a ∈ A, ∀ u ∈ U, k ≤ (C.filter fun x => R a x ∧ R u x).card) :
    A.card * U.card * k ≤
      (A.card+U.card) * (∑ y ∈ C, (C.filter fun x => R y x ∧ tag y ≠ tag x).card) := by
  classical
  let D := fun y => (C.filter fun x => R y x ∧ tag y ≠ tag x).card
  have cn (a u) (ha : a ∈ A) (hu : u ∈ U) :
      k ≤ D a + D u := by
    apply (many a ha u hu).trans
    apply (card_le_card (t := (C.filter fun x => R a x ∧ tag a ≠ tag x) ∪
        (C.filter fun x => R u x ∧ tag u ≠ tag x)) ?_).trans (card_union_le _ _)
    intro x hx
    simp only [mem_filter, mem_union] at *
    rcases hx with ⟨hc, hax, hux⟩
    cases ex : tag x <;> simp [hc,hax,hux,aa a ha,uu u hu]
  have S := sum_le_sum fun (a : α) (ha : a ∈ A) =>
    sum_le_sum fun (u : α) (hu : u ∈ U) => cn a u ha hu
  have aD : ∑ a ∈ A, D a ≤ ∑ y ∈ C, D y :=
    sum_le_sum_of_subset_of_nonneg hA (by intros; omega)
  have uD : ∑ a ∈ U, D a ≤ ∑ y ∈ C, D y :=
    sum_le_sum_of_subset_of_nonneg hU (by intros; omega)
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at S
  change _ ≤ (A.card+U.card) * (∑ y ∈ C, D y)
  calc
    _ = A.card*(U.card*k) := Nat.mul_assoc _ _ _
    _ ≤ _ := S
    _ ≤ U.card*(∑ y ∈ C, D y) + A.card*(∑ y ∈ C, D y) :=
      add_le_add (Nat.mul_le_mul_left _ aD) (Nat.mul_le_mul_left _ uD)
    _ = _ := by ring

end ConvexDiagonal
