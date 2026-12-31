module

public import problems.degiorgi_cartesian_area.lean.NeumannPicardStrong

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

/-- An essential bound on a continuous representative on a nonempty Euclidean
ball holds pointwise even on its boundary. Every relative neighborhood of
a closed-ball point contains a nonempty open subset of the original ball;
Lebesgue measure is strictly positive on that subset. -/
theorem continuousOn_closedBall_bound_of_ae {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] (c : DomainPoint n) {R : ℝ} (hR : 0 < R)
    {f : DomainPoint n → E} {σ : ℝ}
    (hc : ContinuousOn f (closedBall c R))
    (hae : ∀ᵐ x ∂ballMeasure c R, ‖f x‖ ≤ σ) :
    ∀ x ∈ closedBall c R, ‖f x‖ ≤ σ := by
  intro x hx
  by_contra! hxn
  have hn : (fun y => ‖f y‖) ⁻¹' Ioi σ ∈ 𝓝[closedBall c R] x :=
    (hc.norm x hx).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hxn)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hn
  have hxc : x ∈ closure (ball c R) := by
    rw [closure_ball c hR.ne']
    exact hx
  obtain ⟨y,hy,hyε⟩ := Metric.mem_closure_iff.mp hxc ε hε
  let U := ball x ε ∩ ball c R
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUn : U.Nonempty := ⟨y,by exact ⟨by simpa [dist_comm] using hyε,hy⟩⟩
  have hUb : U ⊆ domainBall c R := fun z hz => hz.2
  have hbad : U ⊆ {z | ¬ ‖f z‖ ≤ σ} := by
    intro z hz
    exact not_le.mpr (hsub ⟨hz.1,ball_subset_closedBall hz.2⟩)
  have hnull := measure_mono_null hbad (ae_iff.mp hae)
  have hpos : 0 < ballMeasure c R U := by
    rw [ballMeasure, Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr hUb]
    exact hU.measure_pos volume hUn
  exact hpos.ne' hnull

/-- In particular, the regular representative constructed by iteration inherits
the clipped minimizer's smallness without imposing it as an elliptic premise. -/
theorem neumannState_bound_of_ae_eq {n k : ℕ} {c : DomainPoint n}
    {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞}
    {u v : SobolevField n k} {H : DomainPoint n → HessMat n k} {σ : ℝ}
    (hv : NeumannState c R p v H)
    (heq : v.value =ᵐ[ballMeasure c R] u.value)
    (hu : ∀ᵐ x ∂ballMeasure c R, ‖u.value x‖ ≤ σ) :
    ∀ x ∈ closedBall c R, ‖v.value x‖ ≤ σ := by
  apply continuousOn_closedBall_bound_of_ae c hR hv.2.2.1.continuousOn
  filter_upwards [heq, hu] with x hx hux
  rwa [hx]

end DeGiorgiCartesian
