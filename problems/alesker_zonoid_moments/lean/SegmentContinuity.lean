module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
@[expose] public section
namespace AleskerMoment
open scoped Topology
open Filter
noncomputable section

/-- Perturbing a segment generator perturbs its centered segment by at most
as much in Hausdorff distance. -/
theorem centeredSegment_hausdorff_le {d : ℕ} (u v : Vec d) :
    Metric.hausdorffDist (centeredSegment u) (centeredSegment v) ≤ dist u v := by
  have hscale (t:ℝ) (ht:-1≤t) (ht':t≤1) (u v:Vec d) :
      dist (t•u) (t•v)≤dist u v := by
    rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨ht,ht'⟩)
  apply Metric.hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro x ⟨t,ht,ht',rfl⟩
    exact ⟨t•v,⟨t,ht,ht',rfl⟩,hscale t ht ht' u v⟩
  · rintro x ⟨t,ht,ht',rfl⟩
    refine ⟨t•u,⟨t,ht,ht',rfl⟩,?_⟩
    rw [dist_comm u v]
    exact hscale t ht ht' v u

theorem centeredSegment_hausdorff_tendsto {d : ℕ} {u : ℕ→Vec d} {v:Vec d}
    (h:Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n=>Metric.hausdorffDist (centeredSegment (u n)) (centeredSegment v))
      atTop (𝓝 0) := by
  have H := h.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ=>v) atTop (𝓝 v))
  rw [dist_self] at H
  exact squeeze_zero (fun _=>Metric.hausdorffDist_nonneg) (fun n=>centeredSegment_hausdorff_le (u n) v) H

end
#print axioms centeredSegment_hausdorff_le
#print axioms centeredSegment_hausdorff_tendsto
end AleskerMoment
