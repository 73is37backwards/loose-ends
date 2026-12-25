module

public import problems.steinerberger_sphere_sequence.lean.Support.Height3
public import problems.steinerberger_sphere_sequence.lean.Support.KernelIntegrals
public import problems.steinerberger_sphere_sequence.lean.Support.SphereCoercivity

@[expose] public section


noncomputable section
namespace DistanceVariance.Height3
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal Pointwise InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

def axis : E3 := toLp 2 ((0:E2), (1:ℝ))
lemma axis_norm : ‖axis‖=1 := by rw [axis,WithLp.norm_toLp_snd]; norm_num
lemma axis_inner (x : E3) : ⟪axis,x⟫_ℝ=x.snd := by
  simp [axis,WithLp.prod_inner_apply]

def iso3 (hd : Module.finrank ℝ E=3) : E ≃ₗᵢ[ℝ] E3 :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr (hd.trans dim3.symm))).repr.trans
    ((stdOrthonormalBasis ℝ E3).repr.symm)

def orientedIso3 (hd : Module.finrank ℝ E=3) (e : E) : E ≃ₗᵢ[ℝ] E3 :=
  (iso3 hd).trans ((ℝ ∙ ((iso3 hd) e - axis))ᗮ.reflection)

omit [MeasurableSpace E] [BorelSpace E] in
lemma orientedIso3_axis (hd : Module.finrank ℝ E=3) (e : E) (he : ‖e‖=1) :
    orientedIso3 hd e e=axis := by
  change Submodule.reflection (ℝ ∙ ((iso3 hd) e - axis))ᗮ ((iso3 hd) e)=axis
  apply Submodule.reflection_sub
  rw [(iso3 hd).norm_map,he,axis_norm]

theorem three_uniform_height (hd : Module.finrank ℝ E=3) (e : E) (he : ‖e‖=1) :
    Measure.map (fun u : sphere (0:E) 1 ↦ ⟪e,(u:E)⟫_ℝ) (volume : Measure E).toSphere =
    ENNReal.ofReal (2*Real.pi) • (volume : Measure ℝ).restrict (Icc (-1) 1) := by
  let g := orientedIso3 hd e
  have H := sphereMap_preserving g
  have M : (fun u : sphere (0:E) 1 ↦ ⟪e,(u:E)⟫_ℝ) = height ∘ sphereMap g := by
    funext u
    change ⟪e,(u:E)⟫_ℝ = (g (u:E)).snd
    rw [← axis_inner,← orientedIso3_axis hd e he]
    exact (g.inner_map_map _ _).symm
  rw [M,← Measure.map_map height_meas (sphereMap g).measurable,H.map_eq,height_uniform]

theorem three_sphere_mass (hd : Module.finrank ℝ E=3) :
    (volume : Measure E).toSphere.real univ=4*Real.pi := by
  have H := (sphereMap_preserving (iso3 hd)).measure_preimage_equiv univ
  rw [preimage_univ,sphere_mass] at H
  rw [measureReal_def,H,ENNReal.toReal_ofReal (by positivity)]

lemma three_kernel_axis (hd : Module.finrank ℝ E=3) (e : E) (he : ‖e‖=1) (s t : ℝ)
    (hs : 0≤s) :
    DistanceVariance.sphericalDistanceKernel (s • e) t =
      (4*Real.pi) * DistanceVariance.ProjectedKernel.mean3 s (Real.sqrt t) := by
  let a := Real.sqrt t
  let f : ℝ → ℝ := fun z ↦ Real.sqrt (a^2+s^2-2*a*s*z)
  let h : sphere (0:E) 1 → ℝ := fun u ↦ ⟪e,(u:E)⟫_ℝ
  have hm : Measurable h := by unfold h; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  unfold DistanceVariance.sphericalDistanceKernel
  have eq : (fun u : sphere (0:E) 1 ↦ dist (a • (u:E)) (s • e)) = fun u ↦ f (h u) := by
    funext u
    have hu : ‖(u:E)‖=1 := by simp
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (a • (u:E) - s • e))]
    congr 1
    rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg t), Real.norm_of_nonneg hs,hu,he]
    simp only [real_inner_smul_left,real_inner_smul_right,h,mul_one]
    rw [real_inner_comm (u:E) e]
    ring
  change (∫ u : sphere (0:E) 1, dist (a • (u:E)) (s • e) ∂(volume : Measure E).toSphere)=_
  rw [eq,← integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable]
  change (∫ z, f z ∂Measure.map (fun u : sphere (0:E) 1 ↦ ⟪e,(u:E)⟫_ℝ) (volume : Measure E).toSphere)=_
  rw [three_uniform_height hd e he,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  have H := DistanceVariance.ProjectedKernel.cosine_integral a s (Real.sqrt_nonneg _) hs
  change (1/2:ℝ)*(∫ z in (-1:ℝ)..1,f z)=_ at H
  simp only [smul_eq_mul]
  linarith only [congrArg (fun z : ℝ ↦ (4*Real.pi)*z) H]

theorem three_sphericalDistanceKernel (y : E) (hd : Module.finrank ℝ E=3) (t : ℝ) :
    DistanceVariance.sphericalDistanceKernel y t =
      (4*Real.pi) * DistanceVariance.ProjectedKernel.mean3 ‖y‖ (Real.sqrt t) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  obtain ⟨e,he⟩ := exists_ne (0:E)
  let v : E := ‖e‖⁻¹ • e
  have hv : ‖v‖=1 := by
    rw [show v=‖e‖⁻¹ • e from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg e))]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr he).ne'
  have H : ‖y‖=‖‖y‖ • v‖ := by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg y),hv,mul_one]
  have HH := DistanceVariance.sphericalKernel_radial t H
  change DistanceVariance.sphericalDistanceKernel y t = DistanceVariance.sphericalDistanceKernel (‖y‖ • v) t at HH
  rw [HH,three_kernel_axis hd v hv ‖y‖ t (norm_nonneg _)]

theorem three_sphereChord (hd : Module.finrank ℝ E=3) (e : E) (he : ‖e‖=1) :
    DistanceVariance.sphereChord e = 4/3 := by
  unfold DistanceVariance.sphereChord
  rw [three_sphericalDistanceKernel e hd 1,three_sphere_mass hd,he,Real.sqrt_one]
  norm_num [DistanceVariance.ProjectedKernel.mean3]

#print axioms height_uniform
#print axioms three_uniform_height
#print axioms three_sphericalDistanceKernel
#print axioms three_sphereChord
end DistanceVariance.Height3
