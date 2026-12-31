module

public import problems.degiorgi_cartesian_area.lean.GradientBootstrapProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace BigOperators
noncomputable section

/-- Scalar-valued majorant gives an ordinary Lᵖ triangle bound. -/
theorem lpNorm_two_majorants {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : X→E} {g : X→F} {i : X→ℝ} {a b : ℝ}
    (hp : 1≤p) (ha : 0≤a) (hb : 0≤b) (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g p μ) (hi : MemLp i p μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖≤a*‖g x‖+b*i x) :
    MemLp f p μ ∧ lpNorm μ p f≤a*lpNorm μ p g+b*lpNorm μ p i := by
  let m1 : X→ℝ := a • (fun x => ‖g x‖)
  let m2 : X→ℝ := b • i
  have hm1 : MemLp m1 p μ := hg.norm.const_smul a
  have hm2 : MemLp m2 p μ := hi.const_smul b
  have hm := hm1.add hm2
  have hle : ∀ᵐ x ∂μ, ‖f x‖≤‖(m1+m2) x‖ := by
    filter_upwards [h] with x hx
    change ‖f x‖≤‖a*‖g x‖+b*i x‖
    rw [Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  have hmem := hm.of_le hf hle
  refine ⟨hmem,?_⟩
  have ha1 : lpNorm μ p m1 = a*lpNorm μ p g := by
    change (eLpNorm (a • (fun x => ‖g x‖)) p μ).toReal = a*(eLpNorm g p μ).toReal
    rw [eLpNorm_const_smul,ENNReal.toReal_mul,eLpNorm_norm _ hg.aestronglyMeasurable]
    simp [Real.norm_eq_abs,abs_of_nonneg ha]
  have hb1 : lpNorm μ p m2 = b*lpNorm μ p i := by
    change (eLpNorm (b • i) p μ).toReal = b*(eLpNorm i p μ).toReal
    rw [eLpNorm_const_smul,ENNReal.toReal_mul]
    simp [Real.norm_eq_abs,abs_of_nonneg hb]
  have hh := lpNorm_le_mul zero_le_one hf hm
    (by filter_upwards [hle] with x hx; simpa using hx)
  rw [one_mul] at hh
  exact hh.trans ((lpNorm_add_le hp hm1 hm2).trans_eq (by rw [ha1,hb1]))

/-- Trace is a genuine continuous linear expression in the Hessian. -/
lemma continuous_tensorTrace_bootstrap {n k : ℕ} : Continuous (tensorTrace : HessMat n k→TargetPoint k) := by
  have hc : Continuous (fun H : HessMat n k => WithLp.toLp 2 (fun i : Fin k => ∑ j : Fin n, H (i,j,j))) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    apply continuous_pi
    intro i
    exact continuous_finsetSum _ (fun j _ => PiLp.continuous_apply 2 (fun _ : Fin k × Fin n × Fin n=>ℝ) (i,j,j))
  have he : (tensorTrace : HessMat n k→TargetPoint k) =
      fun H => WithLp.toLp 2 (fun i : Fin k => ∑ j : Fin n, H (i,j,j)) := by
    funext H
    ext i
    exact tensorTrace_apply H i
  rwa [he]

lemma memLp_tensorTrace_bootstrap {n k : ℕ} {c : DomainPoint n} {R : ℝ} {p : ℝ≥0∞}
    {H : DomainPoint n→HessMat n k} (hH : MemLp H p (ballMeasure c R)) :
    MemLp (fun x => tensorTrace (H x)) p (ballMeasure c R) := by
  refine (hH.const_smul (n:ℝ)).of_le
    (continuous_tensorTrace_bootstrap.comp_aestronglyMeasurable hH.aestronglyMeasurable) ?_
  filter_upwards [] with x
  change ‖tensorTrace (H x)‖≤‖(n:ℝ) • H x‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact tensorTrace_norm_le _

/-- Uniform size of fixed-radius local supports, independent of the ball
radius and center, using translation invariance of actual Euclidean volume. -/
def localIndicator {n : ℕ} (x0 : DomainPoint n) : DomainPoint n→ℝ :=
  (closedBall x0 2).indicator 1

theorem localIndicator_bound (n : ℕ) {p : ℝ≥0∞} (hp : p≠0) (hpt : p≠⊤) :
    ∃ V : ℝ, 0≤V ∧ ∀ (c x0 : DomainPoint n) (R : ℝ),
      MemLp (localIndicator x0) p (ballMeasure c R) ∧ normP c R p (localIndicator x0)≤V := by
  let W := (volume (closedBall (0:DomainPoint n) 2)) ^ (1 / p.toReal)
  have hW : W≠⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (isCompact_closedBall _ _).measure_lt_top.ne).ne
  refine ⟨W.toReal,ENNReal.toReal_nonneg,?_⟩
  intro c x0 R
  let μ := ballMeasure c R
  let s := closedBall x0 2
  have hμ : μ s ≤ volume (closedBall (0:DomainPoint n) 2) := by
    rw [← Measure.addHaar_closedBall_center volume x0]
    exact Measure.restrict_le_self _
  have hs : μ s ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne hμ
  have hme : MemLp (localIndicator x0) p μ :=
    memLp_indicator_const p isClosed_closedBall.measurableSet.nullMeasurableSet 1 (Or.inr hs)
  refine ⟨hme,?_⟩
  change (eLpNorm (s.indicator (fun _ => (1:ℝ))) p μ).toReal ≤ W.toReal
  rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet.nullMeasurableSet hp hpt]
  simp only [eNorm_one,one_mul]
  exact ENNReal.toReal_mono hW (ENNReal.rpow_le_rpow hμ (by positivity))

/-- The constant source bound for balls of radius at most one. -/
theorem unit_source_bound (n : ℕ) {p : ℝ≥0∞} (hp : p≠0) (hpt : p≠⊤) :
    ∃ V : ℝ, 0≤V ∧ ∀ (c : DomainPoint n) (R : ℝ), R≤1 →
      MemLp (fun _ : DomainPoint n => (1:ℝ)) p (ballMeasure c R) ∧
      normP c R p (fun _ => (1:ℝ))≤V := by
  let W := (volume (closedBall (0:DomainPoint n) 1)) ^ (1/p.toReal)
  have hW : W≠⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (isCompact_closedBall _ _).measure_lt_top.ne).ne
  refine ⟨W.toReal,ENNReal.toReal_nonneg,?_⟩
  intro c R hR
  let μ := ballMeasure c R
  have hμ : μ univ ≤ volume (closedBall (0:DomainPoint n) 1) := by
    rw [← Measure.addHaar_closedBall_center volume c]
    change volume.restrict (domainBall c R) univ ≤ _
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hR))
  have hμfin : μ univ ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne hμ
  have _ : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμfin⟩
  refine ⟨memLp_const _,?_⟩
  change (eLpNorm (fun _ : DomainPoint n => (1:ℝ)) p μ).toReal ≤ W.toReal
  rw [eLpNorm_const' _ hp hpt]
  simp only [eNorm_one,one_mul]
  exact ENNReal.toReal_mono hW (ENNReal.rpow_le_rpow hμ (by positivity))

end
end DeGiorgiCartesian
