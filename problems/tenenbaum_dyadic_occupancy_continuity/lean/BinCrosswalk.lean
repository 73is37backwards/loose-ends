module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.UyarRatio
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.OpenBins

@[expose] public section

open Finset
namespace Occupancy
noncomputable section

theorem upperBins_mem (n:ℕ) (i:ℤ) :
    i∈floorBins n ↔ ∃ d∈n.divisors,(2:ℝ)^i ≤ (d:ℝ) ∧ (d:ℝ) < (2:ℝ)^(i+1) := by
  constructor
  · intro hi
    obtain ⟨d,hd,h⟩:=Finset.mem_image.mp hi
    obtain ⟨h1,h2⟩:=Int.floor_eq_iff.mp h
    have hd0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    refine ⟨d,hd,?_,?_⟩
    · rw [←Real.rpow_intCast]
      exact (Real.le_logb_iff_rpow_le (by norm_num) hd0).mp h1
    · rw [←Real.rpow_intCast]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num) hd0).mp (by push_cast;exact h2)
  · rintro ⟨d,hd,h1,h2⟩
    have hd0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    rw [←Real.rpow_intCast] at h1 h2
    have a1 := (Real.le_logb_iff_rpow_le (by norm_num) hd0).mpr h1
    have a2 := (Real.logb_lt_iff_lt_rpow (by norm_num) hd0).mpr h2
    exact Finset.mem_image.mpr ⟨d,hd,Int.floor_eq_iff.mpr ⟨a1,by push_cast at a2;exact a2⟩⟩

theorem upper_ratio_card (n:ℕ) :
    upperDyadicRatio n = ((floorBins n).card:ℝ)/(n.divisors.card:ℝ) := by
  unfold upperDyadicRatio
  rw [floorBins_card_phase_zero]

#print axioms upperBins_mem
#print axioms upper_ratio_card
end
end Occupancy

