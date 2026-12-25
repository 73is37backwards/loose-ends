module

public import problems.steinerberger_distance_variance.lean.ProjectionBridge
public import problems.steinerberger_distance_variance.lean.SphereCoercivity

@[expose] public section


noncomputable section
namespace DistanceVariance.AngularProjection
open MeasureTheory Set Metric Function
open scoped RealInnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] [Nontrivial F]

omit [Nontrivial F] in
/-- Radial potentials suffice for spherical averaging; no separate uniqueness or
independence claim for projected angular probability laws is needed. -/
theorem radial_potential_average {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (g : A → F) (hg : Measurable g) (hi : Integrable (fun y => ‖g y‖) μ)
    (hr : IsRadial (fun x : F => ∫ y, dist x (g y) ∂μ)) (x : F) :
    (volume : Measure F).toSphere.real univ * (∫ y, dist x (g y) ∂μ) =
      ∫ y, sphericalDistanceKernel (g y) (‖x‖^2) ∂μ := by
  let σ := (volume : Measure F).toSphere
  have H : Integrable (fun z : UnitSphere F × A => dist (‖x‖ • (z.1:F)) (g z.2)) (σ.prod μ) := by
    refine ((integrable_const ‖x‖).add (hi.comp_snd σ)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    simpa [dist_eq_norm,norm_smul] using (norm_sub_le (‖x‖ • (z.1:F)) (g z.2))
  have H' := integral_integral_swap (f := fun u : UnitSphere F => fun y : A => dist (‖x‖ • (u:F)) (g y)) H
  change (∫ u : UnitSphere F, (∫ y, dist (‖x‖ • (u:F)) (g y) ∂μ) ∂σ) =
    ∫ y, (∫ u : UnitSphere F, dist (‖x‖ • (u:F)) (g y) ∂σ) ∂μ at H'
  have he (u : UnitSphere F) : (∫ y, dist (‖x‖ • (u:F)) (g y) ∂μ) =
      ∫ y, dist x (g y) ∂μ := hr (show ‖‖x‖ • (u:F)‖=‖x‖ by simp [norm_smul])
  simp_rw [he,integral_const,smul_eq_mul] at H'
  simpa only [sphericalDistanceKernel, Real.sqrt_sq (norm_nonneg x)] using H'

/-- The spherical angular law in three dimensions is the only input beyond
radiality and Fubini. The statement exposes its exact normalization. -/
theorem radial_potential_mean3 {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (g : A → F) (hg : Measurable g) (hi : Integrable (fun y => ‖g y‖) μ)
    (hr : IsRadial (fun x : F => ∫ y, dist x (g y) ∂μ))
    (h3 : ∀ (y : F) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure F).toSphere.real univ * ProjectedKernel.mean3 ‖y‖ a)
    (x : F) :
    (∫ y, dist x (g y) ∂μ) = ∫ y, ProjectedKernel.mean3 ‖g y‖ ‖x‖ ∂μ := by
  have H := radial_potential_average μ g hg hi hr x
  simp_rw [h3 _ ‖x‖ (norm_nonneg x),integral_const_mul] at H
  have : NeZero ((volume : Measure F).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  exact (mul_left_cancel₀ (measureReal_univ_pos (μ := (volume : Measure F).toSphere)).ne' H)

section Split
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G]
  [BorelSpace G] [FiniteDimensional ℝ G]
abbrev Split (F G : Type*) := WithLp 2 (F × G)

/-- Lift any rotation of the first factor to the full Euclidean product. -/
def extendIso (e : F ≃ₗᵢ[ℝ] F) : Split F G ≃ₗᵢ[ℝ] Split F G :=
  e.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ G)

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] in
lemma extendIso_fst (e : F ≃ₗᵢ[ℝ] F) (z : Split F G) :
    (extendIso (G:=G) e z).fst = e z.fst := rfl

omit [Nontrivial F] in
theorem projectedSphere_potential_radial (r : ℝ) :
    IsRadial (fun x : F => ∫ y : UnitSphere (Split F G),
      dist x (r • (y:Split F G).fst) ∂(volume : Measure (Split F G)).toSphere) := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro e
  ext x
  have H := (sphereIso_preserving (extendIso (G:=G) e)).integral_comp'
    (fun y : UnitSphere (Split F G) => dist (e x) (r • (y:Split F G).fst))
  change (∫ y : UnitSphere (Split F G), dist (e x) (r • (extendIso (G:=G) e (y:Split F G)).fst)
    ∂(volume : Measure (Split F G)).toSphere) = _ at H
  simp_rw [extendIso_fst,← e.map_smul,e.dist_map] at H
  exact H.symm

omit [Nontrivial F] in
theorem projectedBall_potential_radial :
    IsRadial (fun x : F => ∫ y in ball (0:Split F G) 1, dist x (y:Split F G).fst) := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro e
  ext x
  let k := extendIso (G:=G) e
  have hp : k ⁻¹' ball (0:Split F G) 1 = ball 0 1 := by simp
  have H := k.measurePreserving.setIntegral_preimage_emb k.toMeasurableEquiv.measurableEmbedding
    (fun y : Split F G => dist (e x) y.fst) (ball 0 1)
  rw [hp] at H
  change (∫ y in ball (0:Split F G) 1, dist (e x) (extendIso (G:=G) e y).fst) = _ at H
  simp_rw [extendIso_fst,e.dist_map] at H
  exact H.symm

omit [Nontrivial F] in
private theorem projectedSphere_integrable (r : ℝ) :
    Integrable (fun y : UnitSphere (Split F G) => ‖r • (y:Split F G).fst‖)
      (volume : Measure (Split F G)).toSphere := by
  refine (integrable_const |r|).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _),norm_smul,Real.norm_eq_abs]
  apply mul_le_of_le_one_right (abs_nonneg _)
  have h := WithLp.prod_norm_sq_eq_of_L2 (y:Split F G)
  rw [show ‖(y:Split F G)‖=1 by simp] at h
  nlinarith [sq_nonneg ‖(y:Split F G).snd‖,norm_nonneg (y:Split F G).fst]

omit [Nontrivial F] in
private theorem projectedBall_integrable :
    IntegrableOn (fun y : Split F G => ‖y.fst‖) (ball 0 1) := by
  exact ((WithLp.continuous_fst 2 F G).norm.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem projectedSphere_mean3 (r : ℝ) (x : F)
    (h3 : ∀ (y : F) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure F).toSphere.real univ * ProjectedKernel.mean3 ‖y‖ a) :
    (∫ y : UnitSphere (Split F G), dist x (r • (y:Split F G).fst)
      ∂(volume : Measure (Split F G)).toSphere) =
      ∫ y : UnitSphere (Split F G), ProjectedKernel.mean3 ‖r • (y:Split F G).fst‖ ‖x‖
        ∂(volume : Measure (Split F G)).toSphere :=
  radial_potential_mean3 _ _ (by fun_prop) (projectedSphere_integrable r)
    (projectedSphere_potential_radial r) h3 x

theorem projectedBall_mean3 (x : F)
    (h3 : ∀ (y : F) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure F).toSphere.real univ * ProjectedKernel.mean3 ‖y‖ a) :
    (∫ y in ball (0:Split F G) 1, dist x y.fst) =
      ∫ y in ball (0:Split F G) 1, ProjectedKernel.mean3 ‖y.fst‖ ‖x‖ := by
  have : IsFiniteMeasure ((volume : Measure (Split F G)).restrict (ball 0 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact radial_potential_mean3 _ _ (by fun_prop) projectedBall_integrable projectedBall_potential_radial h3 x

end Split

#print axioms radial_potential_mean3
#print axioms projectedSphere_mean3
#print axioms projectedBall_mean3
end DistanceVariance.AngularProjection
