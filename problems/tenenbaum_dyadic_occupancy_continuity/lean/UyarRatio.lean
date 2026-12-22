module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.UyarBridge

@[expose] public section

open Finset
namespace Occupancy
noncomputable section

/-- Uyar's ratio, expressed using Nat.log in the imported Erdős448 statement,
is literally the upper-bin ratio used by the transfer. -/
theorem uyar_ratio_exact (n:ℕ) :
    upperDyadicRatio n = ((n.divisors.image (Nat.log 2)).card:ℝ)/(n.divisors.card:ℝ) := by
  unfold upperDyadicRatio phaseBins divisorCenters
  rw [Finset.image_image]
  simp only [Function.comp_def,add_zero]
  have he : (fun x:ℕ=>⌊Real.logb 2 (x:ℝ)⌋₊)=Nat.log 2 := by
    funext x
    simpa using Real.natFloor_logb_natCast 2 x
  rw [he]

#print axioms uyar_ratio_exact
end
end Occupancy
