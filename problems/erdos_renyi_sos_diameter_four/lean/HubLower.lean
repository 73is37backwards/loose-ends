module
public import problems.erdos_renyi_sos_diameter_four.lean.HubEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace ERSDiameterFour
open Finset SimpleGraph
variable {W : Type*} [Fintype W]

/-- Explicit sublinear error term in the finite graph estimate. -/
theorem hub_lower [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) (k r : ℕ)
    (hk : 60 ≤ k)
    (hmin : ∀ v, 2 ≤ H.degree v)
    (hrank : ecard H+1 = Fintype.card W+r)
    (hE : ecard H ≤ 31*k) (hq : k ≤ S.card+30)
    (hclose : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      H.Adj s t ∨ ∃ w, H.Adj s w ∧ H.Adj t w)
    (hfar : ∀ h, (H.neighborFinset h ∩ S).card ≤ r+1) :
    (k:ℝ) ≤ (r:ℝ)+1+500*(k:ℝ)^(2/3:ℝ) := by
  let D := (k:ℝ)^(1/3:ℝ)
  have hkn : (0:ℝ) ≤ k := by positivity
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have hD : 1 ≤ D := Real.one_le_rpow h1 (by norm_num)
  have hcube : D^3 = (k:ℝ) := by
    dsimp [D]
    rw [← Real.rpow_mul_natCast hkn]
    norm_num
  have hsquare : D^2 = (k:ℝ)^(2/3:ℝ) := by
    dsimp [D]
    rw [← Real.rpow_mul_natCast hkn]
    ring_nf
  simpa only [hsquare] using hub_lower_param H S k r D hk hD hcube hmin hrank hE hq hclose hfar

end ERSDiameterFour
