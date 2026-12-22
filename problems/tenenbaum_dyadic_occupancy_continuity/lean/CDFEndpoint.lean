module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.LawTransfer
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Occupancy
noncomputable section

/-- Bounded Lipschitz convergence of empirical averages to a real law. -/
def BoundedLipLaw (a:ℕ→ℝ) (μ:Measure ℝ) : Prop :=
  ∀ (f:ℝ→ℝ) (L B:ℝ),0≤L→0<B →
    (∀ x y,|f x-f y|≤L*|x-y|) → (∀x,|f x|≤B) →
    Tendsto (naturalAverage (f∘a)) atTop (𝓝 (∫ x,f x ∂μ))

def distributionCount (a:ℕ→ℝ) (z:ℝ) (N:ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter (fun n=>a n≤z)).card:ℝ)/(N:ℝ)

def cdfIndicator (z x:ℝ) : ℝ := if x≤z then 1 else 0

def ramp (z ε x:ℝ) : ℝ := min 1 (max 0 ((z-x)/ε))

theorem cdfIndicator_eq (z:ℝ) :
    cdfIndicator z = (Set.Iic z).indicator (fun _ : ℝ => (1:ℝ)) := by
  funext x
  simp [cdfIndicator,Set.indicator,Set.mem_Iic]

theorem naturalAverage_indicator (a:ℕ→ℝ) (z:ℝ) (N:ℕ) :
    naturalAverage (cdfIndicator z∘a) N=distributionCount a z N := by
  unfold naturalAverage distributionCount
  simp only [Function.comp_apply,cdfIndicator,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem naturalAverage_mono {f g:ℕ→ℝ} (h:∀n,f n≤g n) (N:ℕ) :
    naturalAverage f N≤naturalAverage g N := by
  unfold naturalAverage
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun n _=>h n)) (by positivity)

theorem ramp_nonneg (z ε x:ℝ) : 0≤ramp z ε x := by
  unfold ramp
  exact le_min (by norm_num) (le_max_left _ _)

theorem ramp_le_one (z ε x:ℝ) : ramp z ε x≤1 := min_le_left _ _

theorem ramp_abs_bound (z ε x:ℝ) : |ramp z ε x|≤1 := by
  rw [abs_of_nonneg (ramp_nonneg z ε x)]
  exact ramp_le_one z ε x

theorem ramp_Lip {ε:ℝ} (hε:0<ε) (z x y:ℝ) :
    |ramp z ε x-ramp z ε y|≤ε⁻¹*|x-y| := by
  unfold ramp
  have H := abs_min_sub_min_le_max 1 (max 0 ((z-x)/ε)) 1 (max 0 ((z-y)/ε))
  simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (max 0 ((z-x)/ε)-max 0 ((z-y)/ε)))] at H
  have H' := abs_max_sub_max_le_max 0 ((z-x)/ε) 0 ((z-y)/ε)
  simp only [sub_self,abs_zero,max_eq_right (abs_nonneg ((z-x)/ε-(z-y)/ε))] at H'
  refine H.trans (H'.trans_eq ?_)
  rw [←sub_div]
  have he : z-x-(z-y)=y-x := by ring
  rw [he,abs_div,abs_of_pos hε,abs_sub_comm,div_eq_mul_inv,mul_comm]

theorem ramp_eq_one {ε:ℝ} (hε:0<ε) {z x:ℝ} (hx:x≤z-ε) :
    ramp z ε x=1 := by
  unfold ramp
  have hh : 1≤(z-x)/ε := (le_div_iff₀ hε).mpr (by linarith)
  exact min_eq_left (hh.trans (le_max_right _ _))

theorem ramp_eq_zero {ε:ℝ} (hε:0<ε) {z x:ℝ} (hx:z≤x) :
    ramp z ε x=0 := by
  unfold ramp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le),min_eq_right (by norm_num)]

theorem ramp_indicator_lower {ε:ℝ} (hε:0<ε) (z x:ℝ) :
    cdfIndicator (z-ε) x≤ramp z ε x := by
  by_cases hx:x≤z-ε
  · simp [cdfIndicator,hx,ramp_eq_one hε hx]
  · simpa [cdfIndicator,hx] using ramp_nonneg z ε x

theorem ramp_indicator_upper {ε:ℝ} (hε:0<ε) (z x:ℝ) :
    ramp z ε x≤cdfIndicator z x := by
  by_cases hx:x≤z
  · simpa [cdfIndicator,hx] using ramp_le_one z ε x
  · simp [cdfIndicator,hx,ramp_eq_zero hε (le_of_not_ge hx)]

theorem ramp_integrable (μ:Measure ℝ) [IsProbabilityMeasure μ] (z ε:ℝ) :
    Integrable (ramp z ε) μ := by
  have hc : Continuous (ramp z ε) := by unfold ramp;fun_prop
  exact Integrable.of_bound hc.measurable.aestronglyMeasurable 1
    (ae_of_all _ (by simpa only [Real.norm_eq_abs] using ramp_abs_bound z ε))

theorem cdfIndicator_integrable (μ:Measure ℝ) [IsProbabilityMeasure μ] (z:ℝ) :
    Integrable (cdfIndicator z) μ := by
  rw [cdfIndicator_eq]
  exact (integrable_const _).indicator measurableSet_Iic

theorem cdfIndicator_integral (μ:Measure ℝ) [IsProbabilityMeasure μ] (z:ℝ) :
    (∫ x,cdfIndicator z x ∂μ)=cdf μ z := by
  rw [cdfIndicator_eq,integral_indicator measurableSet_Iic,integral_const,cdf_eq_real]
  simp [measureReal_def]

theorem ramp_integral_lower (μ:Measure ℝ) [IsProbabilityMeasure μ] (z:ℝ)
    {ε:ℝ} (hε:0<ε) : cdf μ (z-ε)≤∫ x,ramp z ε x ∂μ := by
  rw [←cdfIndicator_integral]
  exact integral_mono (cdfIndicator_integrable μ _) (ramp_integrable μ _ _) (ramp_indicator_lower hε z)

theorem ramp_integral_upper (μ:Measure ℝ) [IsProbabilityMeasure μ] (z:ℝ)
    {ε:ℝ} (hε:0<ε) : (∫ x,ramp z ε x ∂μ)≤cdf μ z := by
  rw [←cdfIndicator_integral]
  exact integral_mono (ramp_integrable μ _ _) (cdfIndicator_integrable μ _) (ramp_indicator_upper hε z)

theorem cdf_continuous_of_no_atoms (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hno:∀ z,μ {z}=0) : Continuous (cdf μ : ℝ→ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have H := (cdf μ).measure_singleton z
  rw [measure_cdf μ,hno z] at H
  have hleft := (cdf μ).mono.leftLim_le (le_rfl : z≤z)
  have he := ENNReal.ofReal_eq_zero.mp H.symm
  apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf μ).rightLim_eq]
  linarith

/-- The empirical counting function converges at every continuity point of
the law, via bounded Lipschitz ramps on both sides. -/
theorem cdf_count_limit (a:ℕ→ℝ) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hLaw:BoundedLipLaw a μ) (z:ℝ) (hc:ContinuousAt (cdf μ : ℝ→ℝ) z) :
    Tendsto (distributionCount a z) atTop (𝓝 (cdf μ z)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hc ((cdf μ z-l)/2) (by linarith)
    let ε := δ/2
    have hε : 0<ε := by dsimp [ε];linarith
    have hdist : dist (z-ε) z<δ := by
      rw [Real.dist_eq]
      dsimp [ε]
      rw [show z-δ/2-z=-(δ/2) by ring,abs_neg,abs_of_pos (by linarith:0<δ/2)]
      linarith
    have H := hNear hdist
    rw [Real.dist_eq] at H
    have hL : l<cdf μ (z-ε) := by linarith [neg_abs_le (cdf μ (z-ε)-cdf μ z)]
    have hinter : l<∫ x,ramp z ε x ∂μ := hL.trans_le (ramp_integral_lower μ z hε)
    have hconv := hLaw (ramp z ε) ε⁻¹ 1 (inv_nonneg.mpr hε.le) (by norm_num)
      (ramp_Lip hε z) (ramp_abs_bound z ε)
    filter_upwards [(tendsto_order.mp hconv).1 l hinter] with N hN
    have havg : naturalAverage (ramp z ε∘a) N≤distributionCount a z N := by
      rw [←naturalAverage_indicator]
      exact naturalAverage_mono (fun n=>ramp_indicator_upper hε z (a n)) N
    exact hN.trans_le havg
  · intro u hu
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hc ((u-cdf μ z)/2) (by linarith)
    let ε := δ/2
    have hε : 0<ε := by dsimp [ε];linarith
    have hdist : dist (z+ε) z<δ := by
      rw [Real.dist_eq]
      dsimp [ε]
      rw [show z+δ/2-z=δ/2 by ring,abs_of_pos (by linarith:0<δ/2)]
      linarith
    have H := hNear hdist
    rw [Real.dist_eq] at H
    have hU : cdf μ (z+ε)<u := by linarith [le_abs_self (cdf μ (z+ε)-cdf μ z)]
    have hinter : (∫ x,ramp (z+ε) ε x ∂μ)<u := (ramp_integral_upper μ (z+ε) hε).trans_lt hU
    have hconv := hLaw (ramp (z+ε) ε) ε⁻¹ 1 (inv_nonneg.mpr hε.le) (by norm_num)
      (ramp_Lip hε _) (ramp_abs_bound _ _)
    filter_upwards [(tendsto_order.mp hconv).2 u hinter] with N hN
    refine ( ?_ : distributionCount a z N≤naturalAverage (ramp (z+ε) ε∘a) N).trans_lt hN
    rw [←naturalAverage_indicator]
    apply naturalAverage_mono
    intro n
    simpa only [Function.comp_apply,add_sub_cancel_right] using ramp_indicator_lower hε (z+ε) (a n)

/-- Hall–Tenenbaum upper bound on the small-ratio counting function,
written with the explicit arbitrary slack for the limsup. -/
def SmallRatioBound (a:ℕ→ℝ) : Prop :=
  ∃ C:ℝ,0≤C ∧ ∀ ε:ℝ,0<ε→ε≤1→∀ δ:ℝ,0<δ→
      ∀ᶠ N in atTop,distributionCount a ε N≤C*ε*Real.log (2/ε)+δ

theorem cdf_zero_of_small_ratio (a:ℕ→ℝ) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hLaw:BoundedLipLaw a μ) (hSmall:SmallRatioBound a) :
    cdf μ 0=0 := by
  obtain ⟨C,hC,hSmall⟩:=hSmall
  have hbound : ∀ ε:ℝ,0<ε→ε≤1→cdf μ 0≤C*ε*Real.log (2/ε) := by
    intro ε hε hε1
    have hlow : cdf μ 0≤∫ x,ramp ε ε x ∂μ := by
      simpa only [sub_self] using ramp_integral_lower μ ε hε
    have hconv := hLaw (ramp ε ε) ε⁻¹ 1 (inv_nonneg.mpr hε.le) (by norm_num)
      (ramp_Lip hε _) (ramp_abs_bound _ _)
    have H : ∀ δ:ℝ,0<δ→(∫ x,ramp ε ε x ∂μ)≤C*ε*Real.log (2/ε)+δ := by
      intro δ hδ
      apply le_of_tendsto hconv
      filter_upwards [hSmall ε hε hε1 δ hδ] with N hN
      refine ( ?_ : naturalAverage (ramp ε ε∘a) N≤distributionCount a ε N).trans hN
      rw [←naturalAverage_indicator]
      exact naturalAverage_mono (fun n=>ramp_indicator_upper hε ε (a n)) N
    exact hlow.trans (le_of_forall_pos_le_add H)
  let ε (n:ℕ) : ℝ := 1/((n:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n=>C*ε n*Real.log (2/ε n)) atTop (𝓝 0) := by
    have H : Continuous (fun x:ℝ=>C*(x*Real.log 2-x*Real.log x)) := by
      exact continuous_const.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)
    have HH := H.continuousAt.tendsto.comp he
    simp only [zero_mul,sub_self,mul_zero] at HH
    apply HH.congr'
    exact Eventually.of_forall (fun n=>by
      have hεn : 0<ε n := by dsimp [ε];positivity
      change C*(ε n*Real.log 2-ε n*Real.log (ε n))=C*ε n*Real.log (2/ε n)
      rw [Real.log_div (by norm_num) hεn.ne']
      ring)
  have hn : cdf μ 0≤0 := le_of_tendsto_of_tendsto'
    tendsto_const_nhds hl (fun n=>hbound (ε n) (by dsimp [ε];positivity)
      (by dsimp [ε];apply (div_le_one (by positivity)).mpr;linarith))
  exact le_antisymm hn (cdf_nonneg μ 0)

#print axioms cdf_continuous_of_no_atoms
#print axioms cdf_count_limit
#print axioms cdf_zero_of_small_ratio

end
end Occupancy

