module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Convention
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open Finset Set MeasureTheory
namespace Occupancy
noncomputable section

/-- Literal phase convention in Uyar, phaseOccupancy and phaseMean:
integer floors and the oriented interval integral from 0 to 1. -/
def uyarPhaseMean (n:ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1,((n.divisors.image (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)+t⌋)).card:ℝ)/n.divisors.card

theorem phase_card_int_nat (n:ℕ) (t:ℝ) (ht:0≤t) :
    (n.divisors.image (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)+t⌋)).card =
    (n.divisors.image (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)+t⌋₊)).card := by
  let A:=n.divisors.image (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)+t⌋₊)
  have he : n.divisors.image (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)+t⌋)=A.map
      ⟨fun i:ℕ=> (i:ℤ),fun _ _ h=>Int.ofNat.inj h⟩ := by
    unfold A
    rw [Finset.map_eq_image,Finset.image_image]
    apply Finset.image_congr
    intro d hd
    apply Int.floor_eq_iff.mpr
    have hnon : 0≤Real.logb 2 (d:ℝ) := Real.logb_nonneg (by norm_num)
      (by exact_mod_cast Nat.pos_of_mem_divisors hd)
    exact ⟨by exact_mod_cast Nat.floor_le (add_nonneg hnon ht),by exact_mod_cast Nat.lt_floor_add_one (Real.logb 2 (d:ℝ)+t)⟩
  rw [he,Finset.card_map]

theorem uyar_phase_mean_exact (n:ℕ) : uyarPhaseMean n = occupancy n := by
  unfold uyarPhaseMean
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_Ico_eq_integral_Ioc,←divisor_phase_mean]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  dsimp only
  rw [phase_card_int_nat n t ht.1]

#print axioms uyar_phase_mean_exact
end
end Occupancy
