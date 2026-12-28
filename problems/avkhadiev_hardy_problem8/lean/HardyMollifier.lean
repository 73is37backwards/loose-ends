module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Filter Set
open scoped Convolution Topology NNReal Pointwise ContDiff
namespace HardyMollifier
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- A bounded Lipschitz function has derivative of its convolution equal
to the convolution with its almost-everywhere Fréchet derivative. -/
theorem convolution_lipschitz_fderiv (f k : E → ℝ) (C : ℝ≥0)
    (hf : LipschitzWith C f) (hcomp : HasCompactSupport f)
    (hk : Integrable k μ) (x₀ : E) :
    HasFDerivAt (fun x => ∫ a, k a * f (x-a) ∂μ)
      (∫ a, k a • fderiv ℝ f (x₀-a) ∂μ) x₀ := by
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuous hf.continuous
  let F : E → E → ℝ := fun x a => k a * f (x-a)
  let F' : E → (E →L[ℝ] ℝ) := fun a => k a • fderiv ℝ f (x₀-a)
  have hmeas : ∀ x : E, AEStronglyMeasurable (F x) μ := fun x =>
    hk.aestronglyMeasurable.mul
      ((hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hint : Integrable (F x₀) μ := by
    refine (hk.norm.const_mul B).mono' (hmeas _) ?_
    filter_upwards with a
    change ‖k a * f (x₀-a)‖ ≤ B * ‖k a‖
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hmeas' : AEStronglyMeasurable F' μ := by
    exact hk.aestronglyMeasurable.smul
      (((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have hLip : ∀ᵐ a ∂μ, ∀ x ∈ (Set.univ : Set E),
      ‖F x a - F x₀ a‖ ≤ ((C:ℝ) * ‖k a‖) * ‖x-x₀‖ := by
    filter_upwards with a x _
    change ‖k a*f (x-a) - k a*f (x₀-a)‖ ≤ _
    rw [← mul_sub, norm_mul]
    have h := hf.norm_sub_le (x-a) (x₀-a)
    rw [sub_sub_sub_cancel_right] at h
    calc
      _ ≤ ‖k a‖ * ((C:ℝ) * ‖x-x₀‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring
  have hd : ∀ᵐ a ∂μ, HasFDerivAt (fun x => F x a) (F' a) x₀ := by
    have hae := (μ.measurePreserving_sub_left x₀).quasiMeasurePreserving.ae
      (hf.ae_differentiableAt_of_real (μ := μ))
    filter_upwards [hae] with a ha
    have h := ha.hasFDerivAt.comp x₀ ((hasFDerivAt_id (𝕜 := ℝ) x₀).sub_const a)
    simpa [F, F', Function.comp_def] using h.const_mul (k a)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F)
    (F' := F') Filter.univ_mem (fun x _ => hmeas x) hint hmeas' hLip
    (hk.norm.const_mul (C:ℝ)) hd).2

variable [HasContDiffBump E]

def mollified (φ : ContDiffBump (0 : E)) (f : E → ℝ) : E → ℝ :=
  φ.normed μ ⋆[lsmul ℝ ℝ, μ] f

theorem fderiv_mollified (φ : ContDiffBump (0 : E)) (f : E → ℝ) (C : ℝ≥0)
    (hf : LipschitzWith C f) (hcomp : HasCompactSupport f) (x : E) :
    fderiv ℝ (mollified μ φ f) x =
      (φ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
  have h := (convolution_lipschitz_fderiv μ f (φ.normed μ) C hf hcomp φ.integrable_normed x).fderiv
  have hfun : mollified μ φ f = fun x => ∫ a, φ.normed μ a * f (x-a) ∂μ := by
    funext y
    simp [mollified, MeasureTheory.convolution_def, lsmul_apply, smul_eq_mul]
  rw [hfun, MeasureTheory.convolution_def]
  simpa only [lsmul_apply] using h

theorem mollified_contDiff (φ : ContDiffBump (0 : E)) (f : E → ℝ) (C : ℝ≥0)
    (hf : LipschitzWith C f) (hcomp : HasCompactSupport f) :
    ContDiff ℝ ∞ (mollified μ φ f) := by
  exact (φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left (lsmul ℝ ℝ) (φ.contDiff_normed (μ := μ))
    (hf.continuous.integrable_of_hasCompactSupport (μ := μ) hcomp).locallyIntegrable

omit [HasContDiffBump E] in
theorem fderiv_locallyIntegrable (f : E → ℝ) (C : ℝ≥0) (hf : LipschitzWith C f) :
    LocallyIntegrable (fderiv ℝ f) μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact μ.integrableOn_of_bounded hK.measure_lt_top.ne
    (measurable_fderiv ℝ f).aestronglyMeasurable
    (ae_of_all _ (fun x => norm_fderiv_le_of_lipschitz ℝ hf))

theorem mollified_bound (φ : ContDiffBump (0 : E)) (f : E → ℝ) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) (x : E) :
    ‖mollified μ φ f x‖ ≤ B := by
  unfold mollified MeasureTheory.convolution
  simp only [lsmul_apply, smul_eq_mul]
  have h : ‖∫ a, φ.normed μ a * f (x-a) ∂μ‖ ≤ ∫ a, φ.normed μ a * B ∂μ := by
    apply norm_integral_le_of_norm_le
    · exact φ.integrable_normed.mul_const B
    · filter_upwards with a
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed a)]
      exact mul_le_mul_of_nonneg_left (hB _) (φ.nonneg_normed a)
  simpa [integral_mul_const, φ.integral_normed] using h

theorem mollified_deriv_bound (φ : ContDiffBump (0 : E)) (f : E → ℝ) (C : ℝ≥0)
    (hf : LipschitzWith C f) (hcomp : HasCompactSupport f) (x : E) :
    ‖fderiv ℝ (mollified μ φ f) x‖ ≤ (C:ℝ) := by
  rw [fderiv_mollified μ φ f C hf hcomp]
  change ‖∫ a, φ.normed μ a • fderiv ℝ f (x-a) ∂μ‖ ≤ ↑C
  have h : ‖∫ a, φ.normed μ a • fderiv ℝ f (x-a) ∂μ‖ ≤
      ∫ a, φ.normed μ a * (C:ℝ) ∂μ := by
    apply norm_integral_le_of_norm_le
    · exact φ.integrable_normed.mul_const _
    · filter_upwards with a
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed a)]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hf) (φ.nonneg_normed a)
  simpa [integral_mul_const, φ.integral_normed] using h

theorem mollified_ae_converges (φ : ℕ → ContDiffBump (0 : E))
    (hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0))
    (hφratio : ∀ᶠ i in atTop, (φ i).rOut ≤ 2 * (φ i).rIn)
    (f : E → ℝ) (C : ℝ≥0) (hf : LipschitzWith C f) (hcomp : HasCompactSupport f) :
    (∀ x, Tendsto (fun i => mollified μ (φ i) f x) atTop (𝓝 (f x))) ∧
    (∀ᵐ x ∂μ, Tendsto (fun i => fderiv ℝ (mollified μ (φ i) f) x) atTop
      (𝓝 (fderiv ℝ f x))) := by
  refine ⟨fun x => ContDiffBump.convolution_tendsto_right_of_continuous hφ hf.continuous x, ?_⟩
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hφratio
    (fderiv_locallyIntegrable μ f C hf)
  filter_upwards [h] with x hx
  simpa only [fderiv_mollified μ (φ _) f C hf hcomp] using hx

theorem mollified_support (φ : ContDiffBump (0 : E)) (f : E → ℝ)
    (hcomp : HasCompactSupport f) (δ : ℝ) (hδ : φ.rOut ≤ δ) :
    tsupport (mollified μ φ f) ⊆ Metric.closedBall (0:E) δ + tsupport f := by
  have hc : IsCompact (Metric.closedBall (0:E) δ + tsupport f) :=
    (isCompact_closedBall _ _).add hcomp
  apply closure_minimal _ hc.isClosed
  unfold mollified
  apply (support_convolution_subset (lsmul ℝ ℝ)).trans
  apply add_subset_add
  · rw [φ.support_normed_eq]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδ)
  · exact subset_closure

theorem mollified_approximants_in_open (Ω : Set E) (ho : IsOpen Ω) (f : E → ℝ)
    (C : ℝ≥0) (hf : LipschitzWith C f) (hcomp : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) :
    ∃ (K : Set E), IsCompact K ∧ K ⊆ Ω ∧ tsupport f ⊆ K ∧
      ∃ (g : ℕ → E → ℝ),
        (∀ i, ContDiff ℝ ∞ (g i) ∧ tsupport (g i) ⊆ K) ∧
        (∀ x, Tendsto (fun i => g i x) atTop (𝓝 (f x))) ∧
        (∀ᵐ x ∂μ, Tendsto (fun i => fderiv ℝ (g i) x) atTop (𝓝 (fderiv ℝ f x))) ∧
        (∀ i x, ‖fderiv ℝ (g i) x‖ ≤ (C:ℝ)) ∧
        (∃ B : ℝ, (∀ x, ‖f x‖ ≤ B) ∧ ∀ i x, ‖g i x‖ ≤ B) := by
  obtain ⟨δ,hδ,hsub⟩ := hcomp.exists_cthickening_subset_open ho hs
  let K := Metric.closedBall (0:E) δ + tsupport f
  have hK : IsCompact K := (isCompact_closedBall _ _).add hcomp
  have hKO : K ⊆ Ω := by
    intro x hx
    apply hsub
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    apply Metric.mem_cthickening_of_dist_le (a+b) b δ _ hb
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha
  have hfK : tsupport f ⊆ K := by
    intro x hx
    exact ⟨0, Metric.mem_closedBall_self hδ.le, x, hx, zero_add _⟩
  let φ : ℕ → ContDiffBump (0:E) := fun i =>
    { rIn := δ / (2*((i:ℝ)+1)), rOut := δ / ((i:ℝ)+1),
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hi : 0 < (i:ℝ)+1 := by positivity
        have hh : δ / (2*((i:ℝ)+1)) = (δ / ((i:ℝ)+1))/2 := by field_simp
        rw [hh]
        have hpos : 0 < δ/((i:ℝ)+1) := div_pos hδ hi
        linarith }
  have hout : ∀ i, (φ i).rOut ≤ δ := by
    intro i
    change δ/((i:ℝ)+1) ≤ δ
    apply (div_le_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hratio : ∀ᶠ i in atTop, (φ i).rOut ≤ 2*(φ i).rIn := by
    filter_upwards with i
    change δ/((i:ℝ)+1) ≤ 2*(δ/(2*((i:ℝ)+1)))
    field_simp
    ring_nf
    norm_num
  have ht : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0) := by
    have hh : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [φ, div_eq_mul_inv] using
      (tendsto_const_nhds (x := δ)).mul (tendsto_inv_atTop_zero.comp hh)
  obtain ⟨hconv,hgrad⟩ := mollified_ae_converges μ φ ht hratio f C hf hcomp
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuous hf.continuous
  refine ⟨K,hK,hKO,hfK,fun i => mollified μ (φ i) f,?_,hconv,hgrad,?_,B,hB,?_⟩
  · intro i
    exact ⟨mollified_contDiff μ (φ i) f C hf hcomp,
      mollified_support μ (φ i) f hcomp δ (hout i)⟩
  · intro i x
    exact mollified_deriv_bound μ (φ i) f C hf hcomp x
  · intro i x
    exact mollified_bound μ (φ i) f B hB x

#print axioms mollified_support
#print axioms mollified_approximants_in_open
#print axioms convolution_lipschitz_fderiv
#print axioms fderiv_mollified
#print axioms mollified_contDiff
#print axioms fderiv_locallyIntegrable
#print axioms mollified_bound
#print axioms mollified_deriv_bound
#print axioms mollified_ae_converges
end
end HardyMollifier

end AvkhadievHardyProblem8
