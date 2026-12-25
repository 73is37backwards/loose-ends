module

public import problems.steinerberger_distance_variance.lean.ProjectionNormFactor

@[expose] public section


noncomputable section
namespace DistanceVariance.SphereProjectionIdentity
open MeasureTheory Set Metric Function AngularProjection ProjectionNormFactor
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- Difference of two independent uniform sphere directions has radial absolute
linear first moments (the two isometries act simultaneously). -/
theorem sphere_diff_radial (r s : ℝ) :
    IsRadial (fun x : E => ∫ w : UnitSphere E × UnitSphere E,
      |⟪x,r • (w.1:E)-s • (w.2:E)⟫| ∂(volume : Measure E).toSphere.prod (volume : Measure E).toSphere) := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g
  ext x
  let k := (sphereIso g).prodCongr (sphereIso g)
  have hk : MeasurePreserving k ((volume : Measure E).toSphere.prod (volume : Measure E).toSphere)
      ((volume : Measure E).toSphere.prod (volume : Measure E).toSphere) :=
    (sphereIso_preserving g).prod (sphereIso_preserving g)
  have H := hk.integral_comp' (fun w : UnitSphere E × UnitSphere E => |⟪g x,r • (w.1:E)-s • (w.2:E)⟫|)
  change (∫ w : UnitSphere E × UnitSphere E, |⟪g x,r • g (w.1:E)-s • g (w.2:E)⟫|
    ∂(volume : Measure E).toSphere.prod (volume : Measure E).toSphere) = _ at H
  simp_rw [← g.map_smul,← g.map_sub,g.inner_map_map] at H
  exact H.symm

theorem sphere_ball_diff_radial (r : ℝ) :
    IsRadial (fun x : E => ∫ w : UnitSphere E × E,
      |⟪x,r • (w.1:E)-w.2⟫| ∂(volume : Measure E).toSphere.prod (volume.restrict (ball 0 1))) := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g
  ext x
  let k := (sphereIso g).prodCongr g.toMeasurableEquiv
  have hp : g ⁻¹' ball (0:E) 1 = ball 0 1 := by simp
  have hg := g.measurePreserving.restrict_preimage (s := ball (0:E) 1) measurableSet_ball
  rw [hp] at hg
  have hk : MeasurePreserving k ((volume : Measure E).toSphere.prod (volume.restrict (ball 0 1)))
      ((volume : Measure E).toSphere.prod (volume.restrict (ball 0 1))) :=
    (sphereIso_preserving g).prod hg
  have H := hk.integral_comp' (fun w : UnitSphere E × E => |⟪g x,r • (w.1:E)-w.2⟫|)
  change (∫ w : UnitSphere E × E, |⟪g x,r • g (w.1:E)-g w.2⟫|
    ∂(volume : Measure E).toSphere.prod (volume.restrict (ball 0 1))) = _ at H
  simp_rw [← g.map_smul,← g.map_sub,g.inner_map_map] at H
  exact H.symm

theorem sphere_diff_I (r s : ℝ) :
    Integrable (fun w : UnitSphere E × UnitSphere E => ‖r • (w.1:E)-s • (w.2:E)‖)
      ((volume : Measure E).toSphere.prod (volume : Measure E).toSphere) := by
  refine (integrable_const (|r|+|s|)).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
  simpa [norm_smul] using norm_sub_le (r • (w.1:E)) (s • (w.2:E))

theorem sphere_ball_diff_I (r : ℝ) :
    Integrable (fun w : UnitSphere E × E => ‖r • (w.1:E)-w.2‖)
      ((volume : Measure E).toSphere.prod (volume.restrict (ball 0 1))) := by
  have h : IntegrableOn (fun y : E => ‖y‖) (ball 0 1) :=
    (continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have : IsFiniteMeasure ((volume : Measure E).restrict (ball 0 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ((integrable_const |r|).add (h.comp_snd (volume : Measure E).toSphere)).mono'
    (by fun_prop) (ae_of_all _ fun w => ?_)
  simpa [norm_smul] using norm_sub_le (r • (w.1:E)) w.2

section Split
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] [Nontrivial F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G]
    [BorelSpace G] [FiniteDimensional ℝ G]

open ProjectionBridge ProjectedKernel

/-- Projection averaging identity, in actual Euclidean product coordinates
with unnormalized surface measures. No projected angular density is assumed. -/
theorem sphere_projection_identity (e : F) (he : ‖e‖=1) (r : ℝ) (hr : 0 ≤ r)
    (h3 : ∀ (y : F) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure F).toSphere.real univ * mean3 ‖y‖ a)
    (t : ℝ) (ht : 0 ≤ t) :
    factor (G:=G) e * (∫ w : UnitSphere (Split F G) × UnitSphere (Split F G),
      dist (Real.sqrt t • (w.1:Split F G)) (r • (w.2:Split F G))
      ∂(volume : Measure (Split F G)).toSphere.prod (volume : Measure (Split F G)).toSphere) =
    ∫ w : UnitSphere (Split F G) × UnitSphere (Split F G),
      projected r ‖(w.1:Split F G).fst‖ ‖(w.2:Split F G).fst‖ t
      ∂(volume : Measure (Split F G)).toSphere.prod (volume : Measure (Split F G)).toSphere := by
  let μ := (volume : Measure (Split F G)).toSphere
  let z : UnitSphere (Split F G) × UnitSphere (Split F G) → Split F G :=
    fun w => Real.sqrt t • (w.1:Split F G)-r • (w.2:Split F G)
  have H := projected_norm_factor (μ.prod μ) z (by dsimp [z]; fun_prop)
    (sphere_diff_I (Real.sqrt t) r) (sphere_diff_radial (Real.sqrt t) r) e he
  have H' : (∫ w : UnitSphere (Split F G) × UnitSphere (Split F G),
      dist (Real.sqrt t • (w.1:Split F G).fst) (r • (w.2:Split F G).fst) ∂μ.prod μ) =
    factor (G:=G) e * (∫ w : UnitSphere (Split F G) × UnitSphere (Split F G),
      dist (Real.sqrt t • (w.1:Split F G)) (r • (w.2:Split F G)) ∂μ.prod μ) := by
    simpa only [dist_eq_norm,z,WithLp.sub_fst,WithLp.smul_fst] using H
  change factor (G:=G) e * (∫ w : UnitSphere (Split F G) × UnitSphere (Split F G),
    dist (Real.sqrt t • (w.1:Split F G)) (r • (w.2:Split F G)) ∂μ.prod μ) = _
  rw [← H']
  have hI : Integrable (fun w : UnitSphere (Split F G) × UnitSphere (Split F G) =>
      dist (Real.sqrt t • (w.1:Split F G).fst) (r • (w.2:Split F G).fst)) (μ.prod μ) := by
    refine (sphere_diff_I (Real.sqrt t) r).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    simpa only [dist_eq_norm,z,WithLp.sub_fst,WithLp.smul_fst] using fst_norm_le (z w)
  rw [integral_prod _ hI]
  have hI' : Integrable (fun w : UnitSphere (Split F G) × UnitSphere (Split F G) =>
    projected r ‖(w.1:Split F G).fst‖ ‖(w.2:Split F G).fst‖ t) (μ.prod μ) := by
    let P : Split F G →L[ℝ] F := (ContinuousLinearMap.fst ℝ F G).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ F G).toContinuousLinearMap
    exact spherical_projected_integrable volume P hr ht
  rw [integral_prod _ hI']
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  change (∫ y : UnitSphere (Split F G), dist (Real.sqrt t • (u:Split F G).fst) (r • (y:Split F G).fst) ∂μ) = _
  rw [projectedSphere_mean3 r _ h3]
  apply integral_congr_ae (ae_of_all _ fun w => ?_)
  unfold projected
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul ht,Real.sqrt_sq (norm_nonneg _)]

omit [Nontrivial F] in
/-- Diagonal averaging normalizes the unnormalized double-sphere integral to
the spherical distance kernel at one radius. -/
theorem doubleSphere_kernel (r t : ℝ) (_hr : 0 ≤ r) (e : Split F G) (he : ‖e‖=1) :
    (∫ w : UnitSphere (Split F G) × UnitSphere (Split F G),
      dist (Real.sqrt t • (w.1:Split F G)) (r • (w.2:Split F G))
      ∂(volume : Measure (Split F G)).toSphere.prod (volume : Measure (Split F G)).toSphere) =
      (volume : Measure (Split F G)).toSphere.real univ * sphericalDistanceKernel (r • e) t := by
  let μ := (volume : Measure (Split F G)).toSphere
  have hi : Integrable (fun w : UnitSphere (Split F G) × UnitSphere (Split F G) =>
      dist (Real.sqrt t • (w.1:Split F G)) (r • (w.2:Split F G))) (μ.prod μ) := by
    simpa [dist_eq_norm] using sphere_diff_I (Real.sqrt t) r
  rw [integral_prod_symm _ hi]
  change (∫ u : UnitSphere (Split F G), sphericalDistanceKernel (r • (u:Split F G)) t ∂μ) = _
  have hx (u : UnitSphere (Split F G)) : sphericalDistanceKernel (r • (u:Split F G)) t =
      sphericalDistanceKernel (r • e) t := sphericalKernel_radial t (by simp [norm_smul,he])
  simp_rw [hx,integral_const,smul_eq_mul]
  rfl

def projection : Split F G →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ F G).comp (WithLp.prodContinuousLinearEquiv 2 ℝ F G).toContinuousLinearMap

omit [Nontrivial F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] in
lemma projection_apply (z : Split F G) : projection z = z.fst := rfl

/-- Spherical distance kernel is represented by a positive integral of
three-dimensional kernels, for every point y and every squared radius t≥0. -/
theorem sphere_kernel_projection (e : F) (he : ‖e‖=1)
    (h3 : ∀ (y : F) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure F).toSphere.real univ * mean3 ‖y‖ a)
    (y : Split F G) (t : ℝ) (ht : 0 ≤ t) :
    sphericalDistanceKernel y t =
      (factor (G:=G) e*(volume : Measure (Split F G)).toSphere.real univ)⁻¹ *
      (∫ w : UnitSphere (Split F G) × UnitSphere (Split F G),
      projected ‖y‖ ‖projection (w.1:Split F G)‖ ‖projection (w.2:Split F G)‖ t
      ∂(volume : Measure (Split F G)).toSphere.prod (volume : Measure (Split F G)).toSphere) := by
  have H := sphere_projection_identity (G:=G) e he ‖y‖ (norm_nonneg _) h3 t ht
  rw [doubleSphere_kernel ‖y‖ t (norm_nonneg _) (inl (G:=G) e) (by rwa [inl_norm])] at H
  have Hy : sphericalDistanceKernel (‖y‖ • inl (G:=G) e) t = sphericalDistanceKernel y t :=
    sphericalKernel_radial t (by simp [norm_smul,inl_norm,he])
  rw [Hy,← mul_assoc] at H
  have : Nontrivial (Split F G) := ⟨⟨inl (G:=G) e,0,by
    intro ht; have H := inl_norm (G:=G) e; rw [ht,norm_zero,he] at H; norm_num at H⟩⟩
  have : NeZero ((volume : Measure (Split F G)).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hp := mul_pos (factor_pos (G:=G) e he) (measureReal_univ_pos (μ := (volume : Measure (Split F G)).toSphere))
  change sphericalDistanceKernel y t = _ * (∫ w : UnitSphere (Split F G) × UnitSphere (Split F G),
      projected ‖y‖ ‖(w.1:Split F G).fst‖ ‖(w.2:Split F G).fst‖ t
      ∂(volume : Measure (Split F G)).toSphere.prod (volume : Measure (Split F G)).toSphere)
  rw [← H,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem split_kernel_concave (e : F) (he : ‖e‖=1)
    (h3 : ∀ (y : F) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure F).toSphere.real univ * mean3 ‖y‖ a)
    (y : Split F G) : ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y) := by
  have hp : 0 ≤ (factor (G:=G) e*(volume : Measure (Split F G)).toSphere.real univ)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (factor_pos (G:=G) e he).le measureReal_nonneg)
  exact (spherical_projection_average_concave (volume : Measure (Split F G)) (projection (F:=F) (G:=G)) (norm_nonneg y) hp).congr
    (fun t ht => (sphere_kernel_projection e he h3 y t ht).symm)

theorem split_kernel_strict [Nontrivial G] (e : F) (he : ‖e‖=1)
    (h3 : ∀ (y : F) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure F).toSphere.real univ * mean3 ‖y‖ a)
    (y : Split F G) : StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y) := by
  obtain ⟨j,hj⟩ : ∃ j : G, ‖j‖=1 := by
    obtain ⟨x,hx⟩ := exists_ne (0:G)
    exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜:=ℝ) hx⟩
  let z : Split F G := WithLp.toLp 2 (0,j)
  have hz : ‖z‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [z,hj]
  have hP : ‖projection (inl (G:=G) e)‖=1 := by simpa [inl,projection_apply] using he
  have hPz : projection z=0 := by simp [z,projection_apply]
  have : Nontrivial (Split F G) := ⟨⟨inl (G:=G) e,0,by
    intro ht; have H := inl_norm (G:=G) e; rw [ht,norm_zero,he] at H; norm_num at H⟩⟩
  have : NeZero ((volume : Measure (Split F G)).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hp : 0 < (factor (G:=G) e*(volume : Measure (Split F G)).toSphere.real univ)⁻¹ :=
    inv_pos.mpr (mul_pos (factor_pos (G:=G) e he) measureReal_univ_pos)
  exact (spherical_projection_average_strict (volume : Measure (Split F G)) (projection (F:=F) (G:=G)) (inl (G:=G) e) z
    (by rwa [inl_norm]) hz hP hPz (norm_nonneg y) hp).congr
    (fun t ht => (sphere_kernel_projection e he h3 y t ht).symm)

#print axioms split_kernel_concave
#print axioms split_kernel_strict

end Split
#print axioms sphere_projection_identity
#print axioms doubleSphere_kernel
end DistanceVariance.SphereProjectionIdentity
