module
public import problems.avkhadiev_hardy_problem8.lean.HardyMovingPath
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure Metric Set Module
open scoped NNReal ENNReal Topology ContDiff
namespace HardySmoothingError
noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def shift (F : Set E3) (a t : ℝ) (ξ x : E3) : E3 :=
  x + (t*a*Metric.infDist x F) • ξ

theorem shift_continuous (F : Set E3) (a t : ℝ) (ξ : E3) :
    Continuous (shift F a t ξ) := by
  unfold shift
  fun_prop

set_option maxHeartbeats 1500000 in
theorem shift_antilipschitz (F : Set E3) (a t : ℝ) (ξ : E3)
    (ha : 0 ≤ a) (ha' : a < 1) (ht : t ∈ Icc (0:ℝ) 1) (hξ : ‖ξ‖ ≤ 1) :
    AntilipschitzWith (Real.toNNReal (1/(1-a))) (shift F a t ξ) := by
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  have hd := (Metric.lipschitz_infDist_pt F).dist_le_mul x y
  simp only [Real.dist_eq] at hd
  have hta : 0 ≤ t*a := mul_nonneg ht.1 ha
  have hta' : t*a ≤ a := by nlinarith [ht.2, ha]
  have hdiff : ‖((t*a)*(Metric.infDist x F-Metric.infDist y F)) • ξ‖ ≤ a*‖x-y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hta]
    calc
      _ ≤ t*a*|Metric.infDist x F-Metric.infDist y F| := by
        simpa using mul_le_mul_of_nonneg_left hξ (mul_nonneg hta (abs_nonneg _))
      _ ≤ a*|Metric.infDist x F-Metric.infDist y F| :=
        mul_le_mul_of_nonneg_right hta' (abs_nonneg _)
      _ ≤ a*‖x-y‖ := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hd) ha
  have hid : x-y = (shift F a t ξ x-shift F a t ξ y) -
      ((t*a)*(Metric.infDist x F-Metric.infDist y F)) • ξ := by
    unfold shift
    rw [mul_sub, sub_smul]
    abel
  have hh := norm_sub_le (shift F a t ξ x-shift F a t ξ y)
      (((t*a)*(Metric.infDist x F-Metric.infDist y F)) • ξ)
  rw [← hid] at hh
  have hb : ‖x-y‖ ≤ ‖shift F a t ξ x-shift F a t ξ y‖ + a*‖x-y‖ := by
    linarith only [hh,hdiff]
  have hpos : 0 < 1-a := sub_pos.mpr ha'
  have hnn : 0 ≤ 1/(1-a) := div_nonneg zero_le_one hpos.le
  rw [Real.coe_toNNReal _ hnn]
  simp only [dist_eq_norm]
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ hpos).2
  linarith

theorem antilipschitz_haar_preimage (T : E3 → E3) (K : ℝ≥0)
    (hT : AntilipschitzWith K T) (s : Set E3) :
    volume (T ⁻¹' s) ≤ (K : ℝ≥0∞)^3 * volume s := by
  have hH : IsAddHaarMeasure (μH[(3:ℝ)] : Measure E3) := by
    have hh : IsAddHaarMeasure (μH[(finrank ℝ E3:ℕ)] : Measure E3) := inferInstance
    simpa [finrank_euclideanSpace] using hh
  let c := addHaarScalarFactor (μH[(3:ℝ)] : Measure E3) volume
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have heq : (μH[(3:ℝ)] : Measure E3) = c • volume :=
    isAddLeftInvariant_eq_smul _ _
  have hh := hT.hausdorffMeasure_preimage_le (d := (3:ℝ)) (by norm_num) s
  rw [heq, smul_apply, smul_apply] at hh
  have he : (K:ℝ≥0∞)^(3:ℝ) = (K:ℝ≥0∞)^(3:ℕ) := by
    exact (ENNReal.rpow_natCast (K:ℝ≥0∞) 3)
  rw [he] at hh
  change (c:ℝ≥0∞)*volume (T ⁻¹' s) ≤ (K:ℝ≥0∞)^3*((c:ℝ≥0∞)*volume s) at hh
  have hcancel : volume (T ⁻¹' s) * (c:ℝ≥0∞) ≤ ((K:ℝ≥0∞)^3 * volume s) * (c:ℝ≥0∞) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  exact (ENNReal.mul_le_mul_iff_left (by exact_mod_cast hc.ne') ENNReal.coe_ne_top).mp hcancel

/-- The actual map preserves the domain and has the relative clearance bounds. -/
theorem shift_clearance (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (a t : ℝ) (ξ x : E3) (hx : x ∉ F) (ha : 0 ≤ a) (ha' : a < 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hξ : ‖ξ‖ ≤ 1) :
    shift F a t ξ x ∉ F ∧
      (1-a)*Metric.infDist x F ≤ Metric.infDist (shift F a t ξ x) F ∧
      Metric.infDist (shift F a t ξ x) F ≤ (1+a)*Metric.infDist x F := by
  apply HardyQHPath.relative_complement_ball_clearance F hF hne x _ hx a ha'
  unfold shift
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg ht.1 ha) Metric.infDist_nonneg)]
  have hd : 0 ≤ Metric.infDist x F := Metric.infDist_nonneg
  have ht' : t*a ≤ a := by nlinarith [ht.2,ha]
  calc
    _ ≤ t*a*Metric.infDist x F*1 := mul_le_mul_of_nonneg_left hξ (mul_nonneg (mul_nonneg ht.1 ha) hd)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right ht' hd

/-- Domination of the actual pushed-forward domain-restricted Haar measure. -/
theorem shift_restrict_map_le (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (a t : ℝ) (ξ : E3) (ha : 0 ≤ a) (ha' : a < 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hξ : ‖ξ‖ ≤ 1) :
    (volume.restrict Fᶜ).map (shift F a t ξ) ≤
      ((Real.toNNReal (1/(1-a)):ℝ≥0):ℝ≥0∞)^3 • (volume.restrict Fᶜ) := by
  let T := shift F a t ξ
  let K := Real.toNNReal (1/(1-a))
  have hTm : Measurable T := (shift_continuous F a t ξ).measurable
  have hT := shift_antilipschitz F a t ξ ha ha' ht hξ
  apply Measure.le_iff.2
  intro s hs
  rw [Measure.map_apply hTm hs, Measure.restrict_apply (hTm hs), smul_apply, Measure.restrict_apply hs]
  change volume (T ⁻¹' s ∩ Fᶜ) ≤ (K:ℝ≥0∞)^3 * volume (s ∩ Fᶜ)
  calc
    _ ≤ volume (T ⁻¹' (s ∩ Fᶜ)) := by
      apply measure_mono
      intro x hx
      exact ⟨hx.1,(shift_clearance F hF hne a t ξ x hx.2 ha ha' ht hξ).1⟩
    _ ≤ _ := antilipschitz_haar_preimage T K hT (s ∩ Fᶜ)

/-- Nonnegative integral distortion, including the actual d^(-2) weight.
No finiteness assumption and no surjectivity of the deformation are required. -/
theorem shift_weighted_lintegral (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (a t : ℝ) (ξ : E3) (ha : 0 ≤ a) (ha' : a < 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hξ : ‖ξ‖ ≤ 1)
    (g : E3 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal ((Metric.infDist x F)^(-2:ℝ)) * g (shift F a t ξ x)
      ∂volume.restrict Fᶜ) ≤
    ENNReal.ofReal ((1+a)^2) * ((Real.toNNReal (1/(1-a)):ℝ≥0):ℝ≥0∞)^3 *
      ∫⁻ z, ENNReal.ofReal ((Metric.infDist z F)^(-2:ℝ)) * g z ∂volume.restrict Fᶜ := by
  let μ := volume.restrict Fᶜ
  let T := shift F a t ξ
  let K := Real.toNNReal (1/(1-a))
  let C := ENNReal.ofReal ((1+a)^2)
  let W := fun z : E3 => ENNReal.ofReal ((Metric.infDist z F)^(-2:ℝ)) * g z
  have hW : Measurable W := by
    unfold W
    exact (ENNReal.measurable_ofReal.comp ((Metric.continuous_infDist_pt F).measurable.pow_const _)).mul hg
  have hTm : Measurable T := (shift_continuous F a t ξ).measurable
  have hbound : ∀ᵐ x ∂μ,
      ENNReal.ofReal ((Metric.infDist x F)^(-2:ℝ)) * g (T x) ≤ C * W (T x) := by
    filter_upwards [ae_restrict_mem hF.isOpen_compl.measurableSet] with x hx
    have hc := shift_clearance F hF hne a t ξ x hx ha ha' ht hξ
    have hx0 : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hne).mp hx
    have hTx0 : 0 < Metric.infDist (T x) F := (hF.notMem_iff_infDist_pos hne).mp hc.1
    have hreal : (Metric.infDist x F)^(-2:ℝ) ≤
        (1+a)^2 * (Metric.infDist (T x) F)^(-2:ℝ) := by
      rw [Real.rpow_neg hx0.le, Real.rpow_neg hTx0.le]
      norm_num
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hx0) (sq_pos_of_pos hTx0)]
      simpa only [one_mul, mul_pow] using pow_le_pow_left₀ hTx0.le hc.2.2 2
    have hh := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (sq_nonneg _)] at hh
    unfold W C
    rw [← mul_assoc]
    gcongr
  calc
    _ ≤ ∫⁻ x, C*W (T x) ∂μ := lintegral_mono_ae hbound
    _ = C*(∫⁻ x, W (T x) ∂μ) := lintegral_const_mul C (hW.comp hTm)
    _ = C*(∫⁻ z, W z ∂μ.map T) := by rw [lintegral_map hW hTm]
    _ ≤ C*(∫⁻ z, W z ∂(K:ℝ≥0∞)^3 • μ) := by
      gcongr
      exact shift_restrict_map_le F hF hne a t ξ ha ha' ht hξ
    _ = _ := by rw [lintegral_smul_measure]; change C * ((K:ℝ≥0∞)^3 * _) = _; rw [← mul_assoc]


/-- Line FTC from the point to one sample in its relative ball. -/
theorem shift_line_bound (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (ξ x : E3) (hx : x ∉ F) (hξ : ‖ξ‖ ≤ 1)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) :
    |u x - u (shift F a 1 ξ x)| ≤ a/(1-a) *
      ∫ t in Icc (0:ℝ) 1, HardyMovingAverage.kernel (fun z => Metric.infDist z F) u (shift F a t ξ x) := by
  let d := fun z : E3 => Metric.infDist z F
  let Y := fun t => shift F a t ξ x
  let v := (a*d x) • ξ
  let D := fun t => fderiv ℝ u (Y t) v
  let G := fun t => HardyMovingAverage.kernel d u (Y t)
  have hd0 : 0 < d x := (hF.notMem_iff_infDist_pos hne).mp hx
  have hY (t : ℝ) : HasDerivAt Y v t := by
    unfold Y shift v
    convert (hasDerivAt_const t x).add (((hasDerivAt_id t).mul_const (a*d x)).smul_const ξ) using 1
    · ext s
      simp only [id_eq]
      rw [mul_assoc]
      rfl
    · simp [d]
  have hcontY : Continuous Y := by unfold Y shift; fun_prop
  have hD (t : ℝ) : HasDerivAt (u ∘ Y) (D t) t :=
    ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hY t))
  have hcontD : Continuous D := by
    unfold D
    exact ((hu.continuous_fderiv (by simp)).comp hcontY).clm_apply continuous_const
  have hcontG : Continuous G := by
    unfold G HardyMovingAverage.kernel d
    exact ((Metric.continuous_infDist_pt F).comp hcontY).mul
      (((hu.continuous_fderiv (by simp)).comp hcontY).norm)
  have hpoint : ∀ t ∈ Icc (0:ℝ) 1, |D t| ≤ a/(1-a)*G t := by
    intro t ht
    have hc := (shift_clearance F hF hne a t ξ x hx ha ha' ht hξ).2.1
    have hpos : 0 < 1-a := sub_pos.mpr ha'
    have hv : ‖v‖ ≤ a*d x := by
      unfold v
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hd0.le)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hξ (mul_nonneg ha hd0.le)
    have hmul : a*d x ≤ a/(1-a)*d (Y t) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpos).2
      have hh := mul_le_mul_of_nonneg_left hc ha
      simpa only [Y,d,mul_assoc,mul_left_comm,mul_comm] using hh
    calc
      _ ≤ ‖fderiv ℝ u (Y t)‖ * ‖v‖ := by rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ u (Y t)‖ * (a/(1-a)*d (Y t)) := mul_le_mul_of_nonneg_left (hv.trans hmul) (norm_nonneg _)
      _ = _ := by unfold G HardyMovingAverage.kernel; ring
  have hFTC : ∫ t in (0:ℝ)..1, D t = u (Y 1) - u (Y 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hcontD.intervalIntegrable _ _)
  have hY0 : Y 0 = x := by simp [Y,shift]
  have hY1 : Y 1 = shift F a 1 ξ x := rfl
  rw [hY0,hY1] at hFTC
  rw [abs_sub_comm, ← hFTC]
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  exact setIntegral_mono_on (hcontD.abs.continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_const.mul hcontG).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hpoint


def intervalProbability : Measure ℝ := volume.restrict (Icc 0 1)

theorem intervalProbability_isProbability : IsProbabilityMeasure intervalProbability := by
  constructor
  simp [intervalProbability, Real.volume_Icc]

theorem intervalProbability_ae : ∀ᵐ t ∂intervalProbability, t ∈ Icc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

set_option maxHeartbeats 400000 in
/-- Twice-integrated weighted distortion over the actual sampling parameters. -/
theorem averaged_shift_weighted_lintegral (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (g : E3 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal ((Metric.infDist x F)^(-2:ℝ)) *
      (∫⁻ ξ, ∫⁻ t, g (shift F a t ξ x) ∂intervalProbability
        ∂HardyMovingAverage.unitBallProbability volume) ∂volume.restrict Fᶜ) ≤
    ENNReal.ofReal ((1+a)^2) * ((Real.toNNReal (1/(1-a)):ℝ≥0):ℝ≥0∞)^3 *
      ∫⁻ z, ENNReal.ofReal ((Metric.infDist z F)^(-2:ℝ)) * g z ∂volume.restrict Fᶜ := by
  let μ := volume.restrict Fᶜ
  let ν := HardyMovingAverage.unitBallProbability (volume : Measure E3)
  let τ := intervalProbability
  let W := fun x : E3 => ENNReal.ofReal ((Metric.infDist x F)^(-2:ℝ))
  let C := ENNReal.ofReal ((1+a)^2) * ((Real.toNNReal (1/(1-a)):ℝ≥0):ℝ≥0∞)^3
  let M := ∫⁻ z, W z*g z ∂μ
  let J := fun x ξ t => W x * g (shift F a t ξ x)
  let : IsProbabilityMeasure ν := HardyMovingAverage.unitBallProbability_isProbability volume
  let : IsProbabilityMeasure τ := intervalProbability_isProbability
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp ((Metric.continuous_infDist_pt F).measurable.pow_const _)
  have hshift : Continuous (fun z : E3 × E3 × ℝ => shift F a z.2.2 z.2.1 z.1) := by
    unfold shift
    fun_prop
  have hJ : Measurable (fun z : E3 × E3 × ℝ => J z.1 z.2.1 z.2.2) :=
    (hW.comp measurable_fst).mul (hg.comp hshift.measurable)
  have h1 (x : E3) (ξ : E3) : Measurable (fun t => g (shift F a t ξ x)) := by
    apply hg.comp
    unfold shift
    fun_prop
  have h2 (x : E3) : Measurable (fun ξ => ∫⁻ t, g (shift F a t ξ x) ∂τ) := by
    apply Measurable.lintegral_prod_right
    apply hg.comp
    unfold shift
    fun_prop
  have hinner : ∀ᵐ ξ ∂ν, ∀ᵐ t ∂τ, (∫⁻ x, J x ξ t ∂μ) ≤ C*M := by
    filter_upwards [HardyMovingAverage.unitBallProbability_ae_norm (volume : Measure E3)] with ξ hξ
    filter_upwards [intervalProbability_ae] with t ht
    exact shift_weighted_lintegral F hF hne a t ξ ha ha' ht hξ g hg
  let ρ := ν.prod τ
  have hJx (x : E3) : Measurable (fun z : E3 × ℝ => J x z.1 z.2) := by
    unfold J
    apply measurable_const.mul
    apply hg.comp
    unfold shift
    fun_prop
  have hJz : Measurable (fun z : E3 × ℝ => ∫⁻ x, J x z.1 z.2 ∂μ) :=
    hJ.lintegral_prod_left'
  change (∫⁻ x, W x * (∫⁻ ξ, ∫⁻ t, g (shift F a t ξ x) ∂τ ∂ν) ∂μ) ≤ C*M
  calc
    _ = ∫⁻ x, ∫⁻ ξ, ∫⁻ t, J x ξ t ∂τ ∂ν ∂μ := by
      congr 1
      funext x
      rw [← lintegral_const_mul _ (h2 x)]
      congr 1
      funext ξ
      rw [← lintegral_const_mul _ (h1 x ξ)]
    _ = ∫⁻ x, ∫⁻ z, J x z.1 z.2 ∂ρ ∂μ := by
      congr 1
      funext x
      exact lintegral_lintegral (hJx x).aemeasurable
    _ = ∫⁻ z, ∫⁻ x, J x z.1 z.2 ∂μ ∂ρ :=
      lintegral_lintegral_swap hJ.aemeasurable
    _ = ∫⁻ ξ, ∫⁻ t, ∫⁻ x, J x ξ t ∂μ ∂τ ∂ν :=
      (lintegral_lintegral (μ:=ν) (ν:=τ) (f:=fun ξ t => ∫⁻ x, J x ξ t ∂μ) hJz.aemeasurable).symm
    _ ≤ ∫⁻ _ : E3, ∫⁻ _ : ℝ, C*M ∂τ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hinner] with ξ hξ
      exact lintegral_mono_ae hξ
    _ = _ := by simp


/-- Continuous integrands on the compact support of the two sampling laws are
integrable, including all p-powers. -/
theorem sampling_integrable_continuous (f : E3 × ℝ → ℝ) (hf : Continuous f) :
    Integrable f ((HardyMovingAverage.unitBallProbability volume).prod intervalProbability) := by
  let ν := HardyMovingAverage.unitBallProbability (volume : Measure E3)
  let τ := intervalProbability
  let ρ := ν.prod τ
  let : IsProbabilityMeasure ν := HardyMovingAverage.unitBallProbability_isProbability volume
  let : IsProbabilityMeasure τ := intervalProbability_isProbability
  let K := closedBall (0:E3) 1 ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKm : MeasurableSet K := measurableSet_closedBall.prod measurableSet_Icc
  have hae : ∀ᵐ z ∂ρ, z ∈ K := by
    apply (ae_prod_iff_ae_ae hKm).2
    filter_upwards [HardyMovingAverage.unitBallProbability_ae_norm (volume : Measure E3)] with ξ hξ
    filter_upwards [intervalProbability_ae] with t ht
    exact ⟨by simpa [mem_closedBall,dist_eq_norm] using hξ,ht⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (by
    filter_upwards [hae] with z hz
    exact hC z hz)

/-- Pointwise power of the smoothing discrepancy is bounded by the double
probability mean of the pth power of the actual kernel. -/
theorem smoothing_pointwise_lintegral (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (x : E3) (hx : x ∉ F)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (p : ℝ) (hp : 1 ≤ p) :
    ENNReal.ofReal (|u x - ∫ ξ, u (shift F a 1 ξ x) ∂HardyMovingAverage.unitBallProbability volume|^p) ≤
      ENNReal.ofReal ((a/(1-a))^p) *
      ∫⁻ ξ, ∫⁻ t, ENNReal.ofReal ((HardyMovingAverage.kernel (fun z => Metric.infDist z F) u
        (shift F a t ξ x))^p) ∂intervalProbability ∂HardyMovingAverage.unitBallProbability volume := by
  let ν := HardyMovingAverage.unitBallProbability (volume : Measure E3)
  let τ := intervalProbability
  let ρ := ν.prod τ
  let : IsProbabilityMeasure ν := HardyMovingAverage.unitBallProbability_isProbability volume
  let : IsProbabilityMeasure τ := intervalProbability_isProbability
  let G := fun z : E3 × ℝ => HardyMovingAverage.kernel (fun z => Metric.infDist z F) u
    (shift F a z.2 z.1 x)
  let c := a/(1-a)
  have hc : 0 ≤ c := div_nonneg ha (sub_pos.mpr ha').le
  have hY : Continuous (fun z : E3 × ℝ => shift F a z.2 z.1 x) := by unfold shift; fun_prop
  have hG : Continuous G := by
    unfold G HardyMovingAverage.kernel
    exact ((Metric.continuous_infDist_pt F).comp hY).mul (((hu.continuous_fderiv (by simp)).comp hY).norm)
  have hG0 (z : E3 × ℝ) : 0 ≤ G z := mul_nonneg Metric.infDist_nonneg (norm_nonneg _)
  have hGi : Integrable G ρ := sampling_integrable_continuous G hG
  have hGpi : Integrable (fun z => ‖G z‖^p) ρ :=
    sampling_integrable_continuous _ (hG.norm.rpow_const (by intro; exact Or.inr (by linarith)))
  have hucont : Continuous (fun ξ => u (shift F a 1 ξ x)) := by
    apply hu.continuous.comp
    unfold shift
    fun_prop
  have hui := HardyMovingBall.unitBallProbability_integrable_continuous
    (volume : Measure E3) (fun ξ => u (shift F a 1 ξ x)) hucont
  have habs : |u x - ∫ ξ, u (shift F a 1 ξ x) ∂ν| ≤ c*(∫ z, G z ∂ρ) := by
    have hsub : |u x - ∫ ξ, u (shift F a 1 ξ x) ∂ν| =
        |∫ ξ, u x - u (shift F a 1 ξ x) ∂ν| := by
      rw [integral_sub (integrable_const _) hui, integral_const]
      simp [ν]
    rw [hsub]
    apply (abs_integral_le_integral_abs).trans
    rw [integral_prod G hGi, ← integral_const_mul]
    apply integral_mono_ae ((integrable_const _).sub hui).abs (hGi.integral_prod_left.const_mul c)
    filter_upwards [HardyMovingAverage.unitBallProbability_ae_norm (volume : Measure E3)] with ξ hξ
    exact shift_line_bound F hF hne a ha ha' ξ x hx hξ u hu
  have hmean := HardyMovingAverage.probability_power_mean ρ p hp G hG.aestronglyMeasurable hGpi
  simp only [Real.norm_eq_abs,abs_of_nonneg (hG0 _)] at hmean
  have hM : 0 ≤ ∫ z, G z^p ∂ρ := integral_nonneg (fun z => Real.rpow_nonneg (hG0 z) _)
  have hb := habs.trans (mul_le_mul_of_nonneg_left hmean hc)
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hb (by linarith : 0 ≤ p)
  rw [Real.mul_rpow hc (Real.rpow_nonneg hM _), ← Real.rpow_mul hM] at hpow
  have hp0 : p ≠ 0 := by linarith
  rw [one_div_mul_cancel hp0, Real.rpow_one] at hpow
  have hE := ENNReal.ofReal_le_ofReal hpow
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc _)] at hE
  have hGpi' : Integrable (fun z => G z^p) ρ := by
    convert hGpi using 1
    ext z
    rw [Real.norm_eq_abs,abs_of_nonneg (hG0 z)]
  rw [ofReal_integral_eq_lintegral_ofReal hGpi' (Filter.Eventually.of_forall (fun z => Real.rpow_nonneg (hG0 z) _))] at hE
  have hmeas : Measurable (fun z => ENNReal.ofReal (G z^p)) :=
    ENNReal.measurable_ofReal.comp (hG.measurable.pow_const p)
  unfold ρ at hE
  rw [lintegral_prod (fun z => ENNReal.ofReal (G z^p)) hmeas.aemeasurable] at hE
  exact hE


/-- Complete Morrey-free smoothing-error pth-power estimate on the actual
arbitrary open complement. The RHS coefficient is exactly
(a/(1-a))^p (1+a)^2 (1-a)^(-3). -/
theorem smoothing_error_lintegral (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (p : ℝ) (hp : 1 ≤ p) :
    (∫⁻ x, ENNReal.ofReal ((Metric.infDist x F)^(-2:ℝ)) *
      ENNReal.ofReal (|u x - ∫ ξ, u (shift F a 1 ξ x) ∂HardyMovingAverage.unitBallProbability volume|^p)
      ∂volume.restrict Fᶜ) ≤
    ENNReal.ofReal ((a/(1-a))^p) *
      (ENNReal.ofReal ((1+a)^2) * ((Real.toNNReal (1/(1-a)):ℝ≥0):ℝ≥0∞)^3) *
      ∫⁻ z, ENNReal.ofReal ((Metric.infDist z F)^(-2:ℝ)) *
        ENNReal.ofReal ((HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z)^p)
      ∂volume.restrict Fᶜ := by
  let μ := volume.restrict Fᶜ
  let ν := HardyMovingAverage.unitBallProbability (volume : Measure E3)
  let τ := intervalProbability
  let W := fun x : E3 => ENNReal.ofReal ((Metric.infDist x F)^(-2:ℝ))
  let g := fun z : E3 => ENNReal.ofReal ((HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z)^p)
  let : IsProbabilityMeasure ν := HardyMovingAverage.unitBallProbability_isProbability volume
  let : IsProbabilityMeasure τ := intervalProbability_isProbability
  let A := ENNReal.ofReal ((a/(1-a))^p)
  let C := ENNReal.ofReal ((1+a)^2) * ((Real.toNNReal (1/(1-a)):ℝ≥0):ℝ≥0∞)^3
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp ((Metric.continuous_infDist_pt F).measurable.pow_const _)
  have hg : Measurable g := by
    unfold g HardyMovingAverage.kernel
    exact ENNReal.measurable_ofReal.comp
      (((Metric.continuous_infDist_pt F).measurable.mul (hu.continuous_fderiv (by simp)).norm.measurable).pow_const _)
  have hJ : Measurable (fun x : E3 => W x * ∫⁻ ξ, ∫⁻ t, g (shift F a t ξ x) ∂τ ∂ν) := by
    apply hW.mul
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    apply hg.comp
    unfold shift
    fun_prop
  calc
    _ ≤ ∫⁻ x, A*(W x*(∫⁻ ξ, ∫⁻ t, g (shift F a t ξ x) ∂τ ∂ν)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hF.isOpen_compl.measurableSet] with x hx
      have hh := smoothing_pointwise_lintegral F hF hne a ha ha' x hx u hu p hp
      rw [mul_left_comm A (W x)]
      gcongr
    _ = A*(∫⁻ x, W x*(∫⁻ ξ, ∫⁻ t, g (shift F a t ξ x) ∂τ ∂ν) ∂μ) :=
      lintegral_const_mul A hJ
    _ ≤ A*(C*∫⁻ z, W z*g z ∂μ) := by
      gcongr
      exact averaged_shift_weighted_lintegral F hF hne a ha ha' g hg
    _ = _ := by rw [← mul_assoc]


def smoothed (F : Set E3) (a : ℝ) (u : E3 → ℝ) (x : E3) : ℝ :=
  ∫ ξ, u (shift F a 1 ξ x) ∂HardyMovingAverage.unitBallProbability volume

theorem smoothed_measurable (F : Set E3) (a : ℝ) (u : E3 → ℝ) (hu : Continuous u) :
    Measurable (smoothed F a u) := by
  let : IsProbabilityMeasure (HardyMovingAverage.unitBallProbability (volume : Measure E3)) :=
    HardyMovingAverage.unitBallProbability_isProbability volume
  have hh : Continuous (fun z : E3 × E3 => u (shift F a 1 z.2 z.1)) := by
    apply hu.comp
    unfold shift
    fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

/-- Real integral and pth-root form, assuming only finite weighted kernel
energy, which is ensured by compactly supported C¹ tests in the domain. -/
theorem smoothing_error_root (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (p : ℝ) (hp : 1 ≤ p)
    (hint : IntegrableOn (fun z => (Metric.infDist z F)^(-2:ℝ) *
      (HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z)^p) Fᶜ) :
    IntegrableOn (fun x => (Metric.infDist x F)^(-2:ℝ) * |u x - smoothed F a u x|^p) Fᶜ ∧
    (∫ x in Fᶜ, (Metric.infDist x F)^(-2:ℝ)*|u x-smoothed F a u x|^p)^(1/p) ≤
      (a/(1-a))*((1+a)^2/(1-a)^3)^(1/p)*
      (∫ z in Fᶜ, (Metric.infDist z F)^(-2:ℝ) *
        (HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z)^p)^(1/p) := by
  let μ := volume.restrict Fᶜ
  let W := fun x : E3 => (Metric.infDist x F)^(-2:ℝ)
  let G := fun z : E3 => HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z
  let A := fun x : E3 => W x * |u x-smoothed F a u x|^p
  let B := fun z : E3 => W z * (G z)^p
  let c := a/(1-a)
  let C := (1+a)^2/(1-a)^3
  have hpos : 0 < 1-a := sub_pos.mpr ha'
  have hc : 0 ≤ c := div_nonneg ha hpos.le
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (pow_nonneg hpos.le _)
  have hW0 (x : E3) : 0 ≤ W x := Real.rpow_nonneg Metric.infDist_nonneg _
  have hG0 (x : E3) : 0 ≤ G x := mul_nonneg Metric.infDist_nonneg (norm_nonneg _)
  have hA0 (x : E3) : 0 ≤ A x := mul_nonneg (hW0 _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hB0 (x : E3) : 0 ≤ B x := mul_nonneg (hW0 _) (Real.rpow_nonneg (hG0 _) _)
  have hAm : Measurable A := by
    unfold A W
    exact ((Metric.continuous_infDist_pt F).measurable.pow_const _).mul
      ((continuous_abs.measurable.comp (hu.continuous.measurable.sub (smoothed_measurable F a u hu.continuous))).pow_const _)
  have hb := smoothing_error_lintegral F hF hne a ha ha' u hu p hp
  have hh : (∫⁻ x, ENNReal.ofReal (A x) ∂μ) ≤
      ENNReal.ofReal (c^p) * (ENNReal.ofReal ((1+a)^2) *
        ((Real.toNNReal (1/(1-a)):ℝ≥0):ℝ≥0∞)^3) * ∫⁻ z, ENNReal.ofReal (B z) ∂μ := by
    simpa only [A,B,W,G,smoothed,ENNReal.ofReal_mul (hW0 _)] using hb
  have hBfinite : (∫⁻ z, ENNReal.ofReal (B z) ∂μ) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable (Filter.Eventually.of_forall hB0)).2 hint
  have hAfin : (∫⁻ z, ENNReal.ofReal (A z) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) hh
  have hAi : Integrable A μ :=
    (lintegral_ofReal_ne_top_iff_integrable hAm.aestronglyMeasurable (Filter.Eventually.of_forall hA0)).1 hAfin
  refine ⟨hAi, ?_⟩
  have hreal := ENNReal.toReal_mono (by finiteness : _ ≠ ⊤) hh
  rw [← ofReal_integral_eq_lintegral_ofReal hAi (Filter.Eventually.of_forall hA0),
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hB0)] at hreal
  repeat rw [ENNReal.toReal_mul] at hreal
  rw [ENNReal.toReal_ofReal (integral_nonneg hA0), ENNReal.toReal_ofReal (integral_nonneg hB0),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hc _), ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_pow,
    ENNReal.coe_toReal, Real.coe_toNNReal _ (div_nonneg zero_le_one hpos.le)] at hreal
  have hcoef : (1+a)^2*(1/(1-a))^3 = C := by unfold C; field_simp
  rw [hcoef] at hreal
  have hroot := Real.rpow_le_rpow (integral_nonneg hA0) hreal (by positivity : 0 ≤ 1/p)
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hc _) hC) (integral_nonneg hB0),
    Real.mul_rpow (Real.rpow_nonneg hc _) hC, ← Real.rpow_mul hc,
    mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one] at hroot
  exact hroot


end
end HardySmoothingError
#print axioms HardySmoothingError.shift_continuous
#print axioms HardySmoothingError.shift_antilipschitz
#print axioms HardySmoothingError.antilipschitz_haar_preimage

#print axioms HardySmoothingError.shift_clearance
#print axioms HardySmoothingError.shift_restrict_map_le
#print axioms HardySmoothingError.shift_weighted_lintegral

#print axioms HardySmoothingError.shift_line_bound

#print axioms HardySmoothingError.intervalProbability_isProbability
#print axioms HardySmoothingError.intervalProbability_ae
#print axioms HardySmoothingError.averaged_shift_weighted_lintegral

#print axioms HardySmoothingError.sampling_integrable_continuous
#print axioms HardySmoothingError.smoothing_pointwise_lintegral

#print axioms HardySmoothingError.smoothing_error_lintegral

#print axioms HardySmoothingError.smoothed_measurable
#print axioms HardySmoothingError.smoothing_error_root

end AvkhadievHardyProblem8
