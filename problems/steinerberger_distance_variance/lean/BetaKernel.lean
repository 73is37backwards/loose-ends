module

public import problems.steinerberger_distance_variance.lean.GeneralHeight
public import problems.steinerberger_distance_variance.lean.SphereCoercivity
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
theorem normalized_kernel_beta (m : ℕ) (hd : Module.finrank ℝ E=m+3) (e:E) (he:‖e‖=1) (r s : ℝ)
    (hr : 0≤r) (hs : 0≤s) :
    sphericalDistanceKernel (s • e) (r^2) / (volume : Measure E).toSphere.real univ =
    ∫ z, Real.sqrt (r^2+s^2-2*r*s*z) ∂HighDimBeta.weightedLaw m := by
  let σ := (volume : Measure E).toSphere
  let ν := (σ univ)⁻¹ • σ
  let h : sphere (0:E) 1 → ℝ := fun u ↦ ⟪e,(u:E)⟫_ℝ
  let f : ℝ → ℝ := fun z ↦ Real.sqrt (r^2+s^2-2*r*s*z)
  have heq : (fun u:sphere (0:E) 1 ↦ dist (r • (u:E)) (s • e)) = fun u ↦ f (h u) := by
    funext u
    have hu : ‖(u:E)‖=1 := by simp
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (r • (u:E)-s • e))]
    congr 1
    rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs,hu,he]
    simp only [real_inner_smul_left,real_inner_smul_right,h,mul_one]
    rw [real_inner_comm (u:E) e]; ring
  have H := DistanceVariance.GeneralHeight.sphere_beta_law m hd e he
  change Measure.map h ν = HighDimBeta.weightedLaw m at H
  rw [← H,integral_map (by unfold h; fun_prop) (by fun_prop),← heq]
  unfold sphericalDistanceKernel
  rw [Real.sqrt_sq hr]
  change (∫ u:sphere (0:E) 1,dist (r • (u:E)) (s • e) ∂σ)/σ.real univ =
    (∫ u:sphere (0:E) 1,dist (r • (u:E)) (s • e) ∂ν)
  rw [show ν=(σ univ)⁻¹ • σ from rfl,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,← measureReal_def]
  ring

omit [Nontrivial E] in
theorem sphereChord_beta (m : ℕ) (hd : Module.finrank ℝ E=m+3) (e:E) (he : ‖e‖=1) :
    sphereChord e = Real.sqrt 2 * ∫ z, Real.sqrt (1-z) ∂HighDimBeta.weightedLaw m := by
  have H := normalized_kernel_beta m hd e he 1 1 zero_le_one zero_le_one
  simp only [one_smul,one_pow,mul_one] at H
  change sphereChord e = _ at H
  rw [H,← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  congr 1; ring
#print axioms normalized_kernel_beta
#print axioms sphereChord_beta
end DistanceVariance
