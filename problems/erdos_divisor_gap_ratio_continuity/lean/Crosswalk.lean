module

public import problems.erdos_divisor_gap_ratio_continuity.lean.ModelEndpoint

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology
namespace GapRatio
noncomputable section
open Occupancy

/-- Transport the published stopped approximation through an isometric
change of statistic on positive integers. -/
theorem stoppedApprox_of_abs_difference (Q R:ℕ→ℝ) (h:StoppedApprox R)
    (he:∀ n a:ℕ,0<n → 0<a → |Q n-Q a|=|R n-R a|) :
    StoppedApprox Q := by
  intro η δ hη hδ
  obtain ⟨a,T,ha,hbig,hbad⟩:=h η δ hη hδ
  refine ⟨a,T,ha,hbig,?_⟩
  filter_upwards [hbad] with N hN
  have H : exceptionCount Q (Q∘a) η N = exceptionCount R (R∘a) η N := by
    unfold exceptionCount
    congr 1
    ext n
    simp only [mem_filter,Finset.mem_Icc,Function.comp_apply]
    apply and_congr_right
    intro hn
    have hn0 : 0<n := by omega
    rw [he n (a n) hn0 (ha n hn0).1]
  rwa [H]

theorem stoppedApprox_complement (Q R:ℕ→ℝ) (h:StoppedApprox R)
    (he:∀ n:ℕ,0<n → Q n=1-R n) :
    StoppedApprox Q := by
  apply stoppedApprox_of_abs_difference Q R h
  intro n a hn ha
  rw [he n hn,he a ha,show (1-R n)-(1-R a)=R a-R n by ring,abs_sub_comm]

theorem distributionCount_pos_congr (Q R:ℕ→ℝ)
    (h:∀ n:ℕ,0<n → Q n=R n) (z:ℝ) (N:ℕ) :
    distributionCount Q z N=distributionCount R z N := by
  unfold distributionCount
  have H : (Finset.Icc 1 N).filter (fun n=>Q n≤z) = (Finset.Icc 1 N).filter (fun n=>R n≤z) := by
    ext n
    simp only [mem_filter,Finset.mem_Icc]
    apply and_congr_right
    intro hn
    rw [h n (by omega)]
  rw [H]

end
end GapRatio

#print axioms GapRatio.stoppedApprox_complement
#print axioms GapRatio.distributionCount_pos_congr

