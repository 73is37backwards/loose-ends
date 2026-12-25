module

public import problems.steinerberger_sphere_sequence.lean.Support.MatchedVariance
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Module
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- At every finite positive volume the normalized law is Lebesgue measure
conditioned on membership. Its two independent copies define the distance variance. -/
def normalizedDistanceVariance (S : Set E) : ℝ :=
  variance (fun w : E × E => dist w.1 w.2)
    ((cond volume S).prod (cond volume S))

theorem normalized_eq_unit {S : Set E} (hm : volume S = 1) :
    normalizedDistanceVariance S = uniformDistanceVariance S := by
  simp [normalizedDistanceVariance,uniformDistanceVariance,ProbabilityTheory.cond,hm]

/-- A positive scalar homothety takes the normalized volume law on S to
the normalized volume law on r*S. -/
theorem homothety_uniform (r : ℝ) (hr : 0 < r) (S : Set E) :
    MeasurePreserving (fun x : E => r • x) (cond volume S) (cond volume (r • S)) := by
  have he : MeasurableEmbedding (fun x : E => r • x) :=
    (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv.measurableEmbedding
  let k := ENNReal.ofReal (r ^ finrank ℝ E)
  have hk0 : k ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have hkT : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap : (volume : Measure E).map (fun x : E => r • x) = k⁻¹ • volume := by
    rw [Measure.map_addHaar_smul volume hr.ne',abs_of_nonneg (by positivity),
        ENNReal.ofReal_inv_of_pos (pow_pos hr _)]
  have heq : (fun x : E => r • x) ⁻¹' (r • S) = S := he.injective.preimage_image S
  have hrestr : ((volume : Measure E).restrict S).map (fun x : E => r • x) =
      k⁻¹ • volume.restrict (r • S) := by
    calc
      _ = ((volume : Measure E).map (fun x : E => r • x)).restrict (r • S) := by
        rw [he.restrict_map, heq]
      _ = _ := by rw [hmap,Measure.restrict_smul]
  refine ⟨he.measurable,?_⟩
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ he.measurable.aemeasurable,hrestr,
      Measure.addHaar_smul_of_nonneg volume hr.le]
  change (volume S)⁻¹ • k⁻¹ • volume.restrict (r • S) =
      (k * volume S)⁻¹ • volume.restrict (r • S)
  rw [smul_smul,ENNReal.mul_inv (.inl hk0) (.inl hkT),mul_comm]

theorem normalized_variance_scale (r : ℝ) (hr : 0 < r) (S : Set E) :
    normalizedDistanceVariance (r • S) = r^2 * normalizedDistanceVariance S := by
  have hp := homothety_uniform r hr S
  have H := (hp.prod hp).variance_fun_comp
    (f := fun w : E × E => dist w.1 w.2) (by fun_prop)
  change variance (fun w : E × E => dist (r • w.1) (r • w.2)) _ =
    normalizedDistanceVariance (r • S) at H
  rw [← H]
  simp only [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr]
  exact variance_const_mul _ _ _

/-- Every positive-finite-volume set in positive dimension admits an explicit
homothety to unit volume; the distance variance scales by its squared length ratio. -/
theorem exists_unit_rescaling [Nontrivial E] (S : Set E) (hn : volume S ≠ 0)
    (hf : volume S ≠ ⊤) : ∃ r : ℝ, 0 < r ∧ volume (r • S) = 1 ∧
    uniformDistanceVariance (r • S) = r^2 * normalizedDistanceVariance S := by
  let m := (volume : Measure E).real S
  have hm : 0 < m := ENNReal.toReal_pos hn hf
  let r := (m⁻¹) ^ ((finrank ℝ E : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hm) _
  have hrpow : r^(finrank ℝ E) = m⁻¹ := Real.rpow_inv_natCast_pow (inv_nonneg.mpr hm.le) Module.finrank_pos.ne'
  have h1 : volume (r • S) = 1 := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le,hrpow,ENNReal.ofReal_inv_of_pos hm]
    change (ENNReal.ofReal (volume S).toReal)⁻¹ * volume S = 1
    rw [ENNReal.ofReal_toReal hf,ENNReal.inv_mul_cancel hn hf]
  exact ⟨r,hr,h1,(normalized_eq_unit h1).symm.trans (normalized_variance_scale r hr S)⟩

/-- The selected homothety preserves second-moment finiteness. -/
theorem unit_rescaling_integrable {S : Set E} (hn : volume S ≠ 0)
    (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume)
    {r : ℝ} (hr : 0 < r) (hu : volume (r • S) = 1) :
    IntegrableOn (fun x : E => ‖x‖^2) (r • S) volume := by
  have hp := homothety_uniform r hr S
  have h : Integrable (fun x : E => ‖x‖^2) (ProbabilityTheory.cond volume S) :=
    h2.smul_measure (ENNReal.inv_ne_top.mpr hn)
  have hc : Integrable (fun x : E => ‖r • x‖^2) (ProbabilityTheory.cond volume S) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow] using h.const_mul (r^2)
  have hh := (hp.integrable_comp (g := fun x : E => ‖x‖^2) (by fun_prop)).mp hc
  simpa only [ProbabilityTheory.cond,hu,inv_one,one_smul,IntegrableOn] using hh

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem homothety_band {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    r • (radialBand (E := E) a b) = radialBand (r^2*a) (r^2*b) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change a ≤ ‖y‖^2 ∧ ‖y‖^2 ≤ b at hy
    change r^2*a ≤ ‖r • y‖^2 ∧ ‖r • y‖^2 ≤ r^2*b
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow]
    exact ⟨mul_le_mul_of_nonneg_left hy.1 (sq_nonneg _),mul_le_mul_of_nonneg_left hy.2 (sq_nonneg _)⟩
  · intro hx
    refine ⟨r⁻¹ • x,?_,smul_inv_smul₀ hr.ne' x⟩
    change r^2*a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ r^2*b at hx
    change a ≤ ‖r⁻¹ • x‖^2 ∧ ‖r⁻¹ • x‖^2 ≤ b
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),mul_pow,inv_pow]
    constructor
    · apply (le_inv_mul_iff₀ (sq_pos_of_pos hr)).mpr
      exact hx.1
    · apply (inv_mul_le_iff₀ (sq_pos_of_pos hr)).mpr
      exact hx.2

end DistanceVariance
#print axioms DistanceVariance.normalized_variance_scale
#print axioms DistanceVariance.exists_unit_rescaling

#print axioms DistanceVariance.unit_rescaling_integrable
#print axioms DistanceVariance.homothety_band
