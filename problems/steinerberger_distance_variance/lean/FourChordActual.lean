module

public import problems.steinerberger_distance_variance.lean.Height4
public import problems.steinerberger_distance_variance.lean.FourChordIntegral
public import problems.steinerberger_distance_variance.lean.DimensionKernel

@[expose] public section


noncomputable section
namespace DistanceVariance.FourChordActual
open Set MeasureTheory Metric Function DistanceVariance.Height4
open scoped RealInnerProductSpace

def axis : E4 := WithLp.toLp 2 ((0:E3),(1:ℝ))
lemma axis_norm : ‖axis‖=1 := by rw [axis,WithLp.norm_toLp_snd]; norm_num
lemma axis_inner (x : E4) : ⟪axis,x⟫=x.snd := by simp [axis,WithLp.prod_inner_apply]

theorem actual_four_sphereChord_axis : sphereChord axis = fourChord := by
  let f : ℝ → ℝ := fun z => Real.sqrt (2-2*z)
  have heq : (fun u : U => dist (u:E4) axis) = f ∘ height := by
    funext u
    unfold f
    change dist (u:E4) axis = Real.sqrt (2-2*(u:E4).snd)
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg ((u:E4)-axis))]
    congr 1
    rw [norm_sub_sq_real,axis_norm,show ‖(u:E4)‖=1 by simp]
    rw [real_inner_comm,axis_inner]
    ring
  unfold sphereChord sphericalDistanceKernel
  simp only [Real.sqrt_one,one_smul]
  rw [heq]
  change (∫ u : U, f (height u) ∂(volume : Measure E4).toSphere) / _ = _
  rw [← integral_map height_meas.aemeasurable (by unfold f; fun_prop),height_uniform,heightLaw,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_height_nonneg _),smul_eq_mul]
  have h : (fun z : ℝ => 3*V*Real.sqrt (1-z^2)*f z) = fun z =>
      (3*V)*(Real.sqrt (2-2*z)*Real.sqrt (1-z^2)) := by funext z; unfold f; ring
  rw [h,integral_const_mul,sphere_mass_real]
  have H := FourPairIntegral.four_chord_normalized
  rw [← H]
  field_simp [Real.pi_ne_zero,V_pos.ne']

theorem actual_four_sphereChord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E=4) (e : E) (he : ‖e‖=1) :
    sphereChord e = fourChord := by
  let g := ActualFourProjection.iso4 hd
  have H := kernel_isometry g e 1
  have hm := (DistanceVariance.Height3.sphereMap_preserving g).measure_preimage_equiv univ
  rw [preimage_univ] at hm
  have hm' : (volume : Measure E).toSphere.real univ = (volume : Measure E4).toSphere.real univ :=
    congrArg ENNReal.toReal hm
  have heq : sphericalDistanceKernel (g e) 1 = sphericalDistanceKernel axis 1 :=
    sphericalKernel_radial 1 (by change ‖g e‖=‖axis‖; rw [g.norm_map,he,axis_norm])
  rw [sphereChord,← H,heq,hm',← sphereChord]
  exact actual_four_sphereChord_axis

#print axioms actual_four_sphereChord
end DistanceVariance.FourChordActual
