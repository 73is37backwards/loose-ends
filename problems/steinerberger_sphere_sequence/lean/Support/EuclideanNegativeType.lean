module

public import problems.steinerberger_sphere_sequence.lean.Support.RealNegativeType
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.EuclideanNegativeType
open Set MeasureTheory Metric Function
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

private def avg (x : E) : ℝ := ∫ u in ball (0:E) 2, |⟪u,x⟫|

private lemma proj_int (x : E) : IntegrableOn (fun u : E => |⟪u,x⟫|) (ball 0 2) volume :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:E) 2)
    (show ContinuousOn (fun u : E => |⟪u,x⟫|) _ by fun_prop)).mono_set ball_subset_closedBall

private lemma avg_rad : IsRadial (avg (E := E)) := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g
  ext x
  have he : MeasurableEmbedding g := g.toMeasurableEquiv.measurableEmbedding
  have hp : g ⁻¹' ball (0:E) 2 = ball 0 2 := by simp
  have h := g.measurePreserving.setIntegral_preimage_emb he (fun u => |⟪u,g x⟫|) (ball 0 2)
  simpa only [hp,g.inner_map_map,comp_apply,avg] using h.symm

private lemma avg_formula (e : E) (he : ‖e‖ = 1) (x : E) : avg x = avg e * ‖x‖ := by
  have H := avg_rad (a := x) (b := ‖x‖ • e) (by simp [norm_smul,he])
  rw [H]
  unfold avg
  simp_rw [real_inner_smul_right,abs_mul,abs_norm,integral_const_mul,mul_comm ‖x‖]

private lemma avg_pos (e : E) (he : ‖e‖ = 1) : 0 < avg e := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun x : E => abs_nonneg ⟪x,e⟫))
    (proj_int e)).mpr
  have hs : IsOpen (support (fun u : E => |⟪u,e⟫|)) :=
    isOpen_ne_fun (by fun_prop) continuous_const
  apply (hs.inter isOpen_ball).measure_pos volume
  refine ⟨e,?_,?_⟩
  · simp [Function.mem_support,he]
  · simp [Metric.mem_ball,he]

omit [FiniteDimensional ℝ E] in
private lemma proj_law_int (μ : Measure E) (hμ : Integrable (fun x : E => ‖x‖) μ) (u : E) :
    Integrable (fun t : ℝ => t) (μ.map (fun x => ⟪u,x⟫)) := by
  apply (integrable_map_measure measurable_id.aestronglyMeasurable (by fun_prop)).mpr
  apply (hμ.const_mul ‖u‖).mono' (by fun_prop)
  exact ae_of_all _ (fun x => abs_real_inner_le_norm u x)

private def projected (μ ν : Measure E) (u : E) : ℝ :=
  ∫ w : E × E, |⟪u,w.1-w.2⟫| ∂μ.prod ν

private lemma proj_push (μ ν : Measure E) [IsProbabilityMeasure ν] (u : E) :
   (∫ w : ℝ × ℝ, |w.1-w.2| ∂(μ.map (fun x => ⟪u,x⟫)).prod (ν.map (fun x => ⟪u,x⟫))) =
      projected μ ν u := by
  rw [Measure.map_prod_map μ ν (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop)]
  simp [projected,inner_sub_right]

private lemma proj_cnd (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E => ‖x‖) μ) (hν : Integrable (fun x : E => ‖x‖) ν) (u : E) :
    projected μ μ u + projected ν ν u ≤ 2*projected μ ν u := by
  simpa only [proj_push] using RealNegativeType.real_distance_negative_type
    (μ.map (fun x => ⟪u,x⟫)) (ν.map (fun x => ⟪u,x⟫)) (proj_law_int μ hμ u) (proj_law_int ν hν u)

private lemma proj_layer (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E => ‖x‖) μ) (hν : Integrable (fun x : E => ‖x‖) ν)
    (e : E) (he : ‖e‖ = 1) :
    IntegrableOn (projected μ ν) (ball (0:E) 2) volume ∧
      (∫ u in ball (0:E) 2, projected μ ν u) = avg e*(∫ w : E × E, ‖w.1-w.2‖ ∂μ.prod ν) := by
  let kmeas : Measure E := volume.restrict (ball (0:E) 2)
  have hn : Integrable (fun w : E × E => ‖w.1-w.2‖) (μ.prod ν) := by
    refine ((hμ.comp_fst ν).add (hν.comp_snd μ)).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
    simpa using norm_sub_le w.1 w.2
  have hj : Integrable (fun z : (E × E) × E => |⟪z.2,z.1.1-z.1.2⟫|) ((μ.prod ν).prod kmeas) := by
    apply (integrable_prod_iff (μ := μ.prod ν) (ν := kmeas)
      (f := fun z : (E × E) × E => |⟪z.2,z.1.1-z.1.2⟫|) (by fun_prop)).mpr
    constructor
    · exact ae_of_all _ (fun w : E × E => proj_int (w.1-w.2))
    · have hnorm (a : ℝ) : ‖|a|‖ = |a| := by simp
      simp only [hnorm]; change Integrable (fun w : E × E => avg (w.1-w.2)) (μ.prod ν)
      have hfun : (fun w : E × E => avg (w.1-w.2)) = (fun w : E × E => avg e*‖w.1-w.2‖) :=
        funext fun w => avg_formula e he (w.1-w.2)
      rw [hfun]; exact hn.const_mul _
  refine ⟨hj.integral_prod_right,?_⟩
  have h := integral_integral_swap (μ := μ.prod ν) (ν := kmeas)
    (f := fun w : E × E => fun u : E => |⟪u,w.1-w.2⟫|) hj
  change (∫ w : E × E, avg (w.1-w.2) ∂μ.prod ν) = ∫ u in ball (0:E) 2, projected μ ν u at h
  have hfun : (fun w : E × E => avg (w.1-w.2)) = (fun w : E × E => avg e*‖w.1-w.2‖) :=
    funext fun w => avg_formula e he (w.1-w.2)
  rw [hfun, integral_const_mul] at h
  exact h.symm

/-- Every finite-dimensional real Euclidean distance kernel has negative type for
arbitrary probability measures with a finite first moment. A unit vector only
specifies that the dimension is positive. -/
theorem euclidean_distance_negative_type (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E => ‖x‖) μ) (hν : Integrable (fun x : E => ‖x‖) ν)
    (e : E) (he : ‖e‖ = 1) :
    (∫ w : E × E, ‖w.1-w.2‖ ∂μ.prod μ) + (∫ w : E × E, ‖w.1-w.2‖ ∂ν.prod ν) ≤
      2*(∫ w : E × E, ‖w.1-w.2‖ ∂μ.prod ν) := by
  obtain ⟨h1,e1⟩ := proj_layer μ μ hμ hμ e he
  obtain ⟨h2,e2⟩ := proj_layer ν ν hν hν e he
  obtain ⟨h3,e3⟩ := proj_layer μ ν hμ hν e he
  have h := integral_mono (h1.add h2) (h3.const_mul 2) (proj_cnd μ ν hμ hν)
  change ∫ u in ball (0:E) 2, (projected μ μ u + projected ν ν u) ≤ _ at h
  rw [integral_add h1 h2,integral_const_mul,e1,e2,e3] at h
  apply (le_of_mul_le_mul_left _ (avg_pos e he))
  linarith only [h]

omit [FiniteDimensional ℝ E] in
private lemma char_projection (μ : Measure E) (u : E) (r : ℝ) :
    charFun (μ.map (fun x => ⟪u,x⟫)) r = charFun μ (r • u) := by
  rw [charFun_apply_real,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp only [real_inner_smul_right,Complex.ofReal_mul,real_inner_comm u]

/-- Equality in Euclidean negative type detects equality of the entire probability laws. -/
theorem eq_of_euclidean_energy_eq (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E => ‖x‖) μ) (hν : Integrable (fun x : E => ‖x‖) ν)
    (e : E) (he : ‖e‖ = 1)
    (H : (∫ w : E × E, ‖w.1-w.2‖ ∂μ.prod μ) + (∫ w : E × E, ‖w.1-w.2‖ ∂ν.prod ν) =
      2*(∫ w : E × E, ‖w.1-w.2‖ ∂μ.prod ν)) : μ = ν := by
  obtain ⟨i1,e1⟩ := proj_layer μ μ hμ hμ e he
  obtain ⟨i2,e2⟩ := proj_layer ν ν hν hν e he
  obtain ⟨i3,e3⟩ := proj_layer μ ν hμ hν e he
  have ieq : (∫ u in ball (0:E) 2, (projected μ μ u + projected ν ν u)) =
      ∫ u in ball (0:E) 2, 2*projected μ ν u := by
    rw [integral_add i1 i2,integral_const_mul,e1,e2,e3]
    linear_combination avg e * H
  have hAE := (integral_eq_iff_of_ae_le (i1.add i2) (i3.const_mul 2)
    (ae_of_all _ (proj_cnd μ ν hμ hν))).mp ieq
  have laws : ∀ᵐ u ∂volume.restrict (ball (0:E) 2),
      μ.map (fun x => ⟪u,x⟫) = ν.map (fun x => ⟪u,x⟫) := by
    filter_upwards [hAE] with u hu
    apply RealNegativeType.eq_of_real_energy_eq _ _ (proj_law_int μ hμ u) (proj_law_int ν hν u)
    simpa only [proj_push,Pi.add_apply] using hu
  apply Measure.ext_of_charFun
  funext t
  let R : ℝ := 1+‖t‖
  have hR : 0 < R := by dsimp [R]; positivity
  have weak : (fun u : E => charFun μ (R • u)) =ᵐ[volume.restrict (ball (0:E) 2)]
      (fun u : E => charFun ν (R • u)) := by
    filter_upwards [laws] with u hu
    rw [← char_projection μ u R, ← char_projection ν u R, hu]
  have strong := Measure.eqOn_open_of_ae_eq weak isOpen_ball (by fun_prop) (by fun_prop)
  have inside : R⁻¹ • t ∈ ball (0:E) 2 := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    rw [← div_eq_inv_mul,div_lt_iff₀ hR]
    dsimp [R]; linarith only [norm_nonneg t]
  have hh := strong inside
  simpa only [smul_inv_smul₀ hR.ne'] using hh

/-- Strong negative type for the ordinary Euclidean norm and distinct first-moment laws. -/
theorem euclidean_strict_negative_type (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E => ‖x‖) μ) (hν : Integrable (fun x : E => ‖x‖) ν)
    (e : E) (he : ‖e‖ = 1) (hne : μ ≠ ν) :
    (∫ w : E × E, ‖w.1-w.2‖ ∂μ.prod μ) + (∫ w : E × E, ‖w.1-w.2‖ ∂ν.prod ν) <
      2*(∫ w : E × E, ‖w.1-w.2‖ ∂μ.prod ν) :=
  lt_of_le_of_ne (euclidean_distance_negative_type μ ν hμ hν e he)
     (fun hh => hne (eq_of_euclidean_energy_eq μ ν hμ hν e he hh))

end DistanceVariance.EuclideanNegativeType
#print axioms DistanceVariance.EuclideanNegativeType.euclidean_distance_negative_type

#print axioms DistanceVariance.EuclideanNegativeType.euclidean_strict_negative_type
