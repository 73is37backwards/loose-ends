module

public import problems.tenenbaum_occupancy_full_support.lean.Tail
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.ModelLaw

@[expose] public section

open Set Filter MeasureTheory Occupancy
open scoped Topology ENNReal
namespace OccupancySupport
noncomputable section

/-- At arbitrarily late deterministic cutoffs, the event of a nearly full
rough-tail occupancy has positive measure. Only the already established
positivity of the limiting unit-width occupancy is required. -/
theorem wideTail_good_positive (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (ε:ℝ) (hε:0<ε) (K:ℕ)
    (hZ:∀ᵐ v ∂fullModel e,0<limitOccupancy e v) :
    ∃ H≥K,0<fullModel e {v | 1-ε<wideTailLimit s e H v} := by
  by_contra! h
  have H0 : ∀ H:ℕ,∀ᵐ v ∂fullModel e, K≤H → wideTailLimit s e H v≤1-ε := by
    intro H
    by_cases hHK : K≤H
    · have hzero : fullModel e {v | 1-ε<wideTailLimit s e H v}=0 := le_antisymm (h H hHK) bot_le
      have hh := (ae_iff).mpr (show fullModel e {v | ¬wideTailLimit s e H v≤1-ε}=0 from by
        simpa only [not_le] using hzero)
      filter_upwards [hh] with v hv _
      exact hv
    · exact ae_of_all _ (fun _ hv=>False.elim (hHK hv))
  have hall := ae_all_iff.mpr H0
  have hbad : ∀ᵐ v ∂fullModel e, False := by
    filter_upwards [hZ,hall] with v hv hno
    have ht:=wideTailLimit_tendsto_one s hs e v hv
    obtain ⟨J,hJ⟩:=eventually_atTop.mp (ht.eventually (lt_mem_nhds (show 1-ε<1 by linarith)))
    exact (not_lt_of_ge (hno (max J K) (le_max_right _ _))) (hJ _ (le_max_left _ _))
  have H := ae_iff.mp hbad
  simp at H

#print axioms wideTail_good_positive
end
end OccupancySupport
