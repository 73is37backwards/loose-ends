module
public import problems.kucheriaviy_log_density.lean.CriticalMaximum
public import problems.kucheriaviy_log_density.lean.LiteralDensity

@[expose] public section

namespace Kucheriaviy
open Finset

/-- Maximizing the weighted mass before normalizing is the same as the literal
maximal density in the source question, for all nonnegative z and all N. -/
theorem maximumDensity_eq_Dz {z : ℝ} (hz : 0≤z) (N : ℕ) :
    maximumDensity z N=Dz z N := by
  have hden : 0≤totalWeight z N := Finset.sum_nonneg (fun a _=>weight_nonneg hz a)
  have hgreat : IsGreatest (densityValues z N) (maximumDensity z N) := by
    constructor
    · obtain ⟨A,hs,hp,he⟩ := maximumMass_attained z N
      refine ⟨A,hs,hp,?_⟩
      unfold maximumDensity density totalWeight at *
      rw [he]
    · rintro r ⟨A,hs,hp,rfl⟩
      change (∑ a∈A,weight z a)/totalWeight z N ≤ maximumMass z N/totalWeight z N
      exact div_le_div_of_nonneg_right (mass_le_maximum z N A hs hp) hden
  exact hgreat.csSup_eq.symm

theorem Dz_eq_maximumDensity {z : ℝ} (hz : 0≤z) (N : ℕ) :
    Dz z N=maximumDensity z N := (maximumDensity_eq_Dz hz N).symm

end Kucheriaviy
