module
public import problems.erdos_prime_occupation.lean.CosineMoment
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Gaussian.Real
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace PrimeOccupation
noncomputable section

def symmetrized (μ:Measure ℝ) : Measure ℝ :=
  (1/2:ℝ≥0∞) • (μ+μ.map (fun x:ℝ=>-x))

instance symmetrized_probability (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmetrized μ) := by
  constructor
  unfold symmetrized
  rw [smul_apply,add_apply,Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp
  rw [show (1:ℝ≥0∞)+1=2 by norm_num]
  exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)

def asProbability (μ:Measure ℝ) [IsProbabilityMeasure μ] : ProbabilityMeasure ℝ :=
  ⟨μ,inferInstance⟩

theorem finite_integrable_imagExp (μ:Measure ℝ) [IsFiniteMeasure μ] (t:ℝ) :
    Integrable (fun x:ℝ=>Complex.exp ((t:ℂ)*x*Complex.I)) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  apply ae_of_all
  intro x
  rw [←Complex.ofReal_mul,Complex.norm_exp_mul_I]
  simp

theorem symmetrized_charFun (μ:Measure ℝ) [IsProbabilityMeasure μ] (t:ℝ) :
    charFun (symmetrized μ) t=((∫ x,Real.cos (t*x)∂μ):ℂ) := by
  let ν:=μ.map (fun x:ℝ=>-x)
  have hν:IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun x:ℝ=>-x) μ)).2 inferInstance
  have ha:=finite_integrable_imagExp μ t
  have hb:=finite_integrable_imagExp ν t
  have hc:=finite_integrable_imagExp μ (-t)
  rw [charFun_apply_real,symmetrized,integral_smul_measure,integral_add_measure ha hb]
  rw [integral_map (by fun_prop : AEMeasurable (fun x:ℝ=>-x) μ) (by fun_prop)]
  have he : (fun x:ℝ=>Complex.exp ((t:ℂ)*x*Complex.I))+
      (fun x:ℝ=>Complex.exp ((t:ℂ)*↑(-x)*Complex.I)) =
      fun x:ℝ=>(2:ℂ)*↑(Real.cos (t*x)) := by
    funext x
    simp only [Pi.add_apply,Complex.ofReal_neg,←Complex.ofReal_mul,mul_neg,Complex.exp_mul_I,
      Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
    ring
  have hn : Integrable (fun x:ℝ=>Complex.exp ((t:ℂ)*↑(-x)*Complex.I)) μ := by
    convert hc using 1
    funext x
    push_cast
    ring_nf
  rw [←integral_add ha hn]
  change ((1/2:ℝ≥0∞).toReal) • (∫ x,((fun x:ℝ=>Complex.exp ((t:ℂ)*x*Complex.I))+
      (fun x:ℝ=>Complex.exp ((t:ℂ)*↑(-x)*Complex.I))) x∂μ)=_
  rw [he,integral_const_mul,integral_complex_ofReal]
  norm_num [ENNReal.toReal_div,Complex.real_smul];ring

theorem symmetrized_abs (μ:Measure ℝ) [IsProbabilityMeasure μ] (t:ℝ) :
    symmetrized μ {x:ℝ | |x| ≤ t}=μ {x:ℝ | |x| ≤ t} := by
  have hm:MeasurableSet {x:ℝ | |x| ≤ t}:=measurableSet_le (by fun_prop) measurable_const
  have he: (fun x:ℝ=>-x)⁻¹' {x:ℝ | |x| ≤ t}={x:ℝ | |x| ≤ t}:=by ext x;simp
  rw [symmetrized,smul_apply,add_apply,Measure.map_apply (by fun_prop) hm,he,←two_mul]
  change (1/2:ℝ≥0∞) * (2 * μ {x:ℝ | |x| ≤ t}) = _
  rw [one_div, ←mul_assoc, ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num), one_mul]

theorem even_moments_half_normal (μ:ℕ→Measure ℝ) [∀n,IsProbabilityMeasure (μ n)]
    (hSupp:∀n,∀ᵐx ∂μ n,0≤x)
    (hInt:∀n k,Integrable (fun x:ℝ=>x^(2*k)) (μ n))
    (hMom:∀k,Tendsto (fun n=>∫x,x^(2*k)∂μ n) atTop (𝓝 (evenGaussMoment k))) :
    ∀t:ℝ,Tendsto (fun n=>(μ n).real (Iic t)) atTop
      (𝓝 ((gaussianReal 0 1).real {x:ℝ | |x| ≤ t})) := by
  let ν (n:ℕ):ProbabilityMeasure ℝ:=asProbability (symmetrized (μ n))
  let G:ProbabilityMeasure ℝ:=asProbability (gaussianReal 0 1)
  have hconv:Tendsto ν atTop (𝓝 G) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    change Tendsto (fun n=>charFun (symmetrized (μ n)) t) atTop (𝓝 (charFun (gaussianReal 0 1) t))
    simp_rw [symmetrized_charFun]
    have H := Complex.continuous_ofReal.continuousAt.tendsto.comp (cosine_moment_limit μ hInt hMom t)
    rw [charFun_gaussianReal]
    convert H using 1
    · funext n
      rw [Function.comp_apply, integral_complex_ofReal]
    · rw [Complex.ofReal_exp]; push_cast; ring
  intro t
  have hm : ∀n, (μ n) (Iic t)=(ν n:Measure ℝ) {x:ℝ | |x| ≤ t} := by
    intro n
    change (μ n) (Iic t)=symmetrized (μ n) {x:ℝ | |x| ≤ t}
    rw [symmetrized_abs]
    apply measure_congr
    filter_upwards [hSupp n] with x hx
    simp [abs_of_nonneg hx]
  have hfront : (G:Measure ℝ) (frontier {x:ℝ | |x| ≤ t})=0 := by
    change gaussianReal 0 1 (frontier {x:ℝ | |x| ≤ t})=0
    by_cases ht:0≤t
    · have he:{x:ℝ | |x| ≤ t}=Icc (-t) t := by ext x; change |x| ≤ t ↔ -t ≤ x ∧ x ≤ t; exact abs_le
      rw [he,frontier_Icc (by linarith)]
      let := nullSingletonClass_gaussianReal (μ:=0) (v:=1) (by norm_num)
      change gaussianReal 0 1 ({-t} ∪ {t}) = 0
      exact measure_union_null (measure_singleton _) (measure_singleton _)
    · have he:{x:ℝ | |x| ≤ t}=∅:=by ext x;simp [show ¬ |x| ≤ t by linarith [abs_nonneg x]]
      simp [he]
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv hfront
  have H' := (ENNReal.continuousAt_toReal (measure_ne_top (G:Measure ℝ) _)).tendsto.comp H
  change Tendsto (fun n=>((ν n:Measure ℝ) {x:ℝ | |x| ≤ t}).toReal) atTop (𝓝 ((gaussianReal 0 1) {x:ℝ | |x| ≤ t}).toReal) at H'
  simp_rw [←hm] at H'
  exact H'

#print axioms even_moments_half_normal
end
end PrimeOccupation

