module

public import problems.steinerberger_distance_variance.lean.ActualFourProjection
public import problems.steinerberger_distance_variance.lean.FourPairIntegral
public import problems.steinerberger_distance_variance.lean.BallReduction

@[expose] public section


noncomputable section
namespace DistanceVariance.FourMeanActual
open Set MeasureTheory Metric Function AngularProjection ProjectionNormFactor SphereProjectionIdentity
open ProjectedBallLaw ActualFourProjection FourProjection ProjectedKernel BallReduction
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Difference of two independent uniform ball points has radial absolute
linear first moments. -/
theorem ball_diff_radial :
    IsRadial (fun x : E => ∫ w : E × E,
      |⟪x,w.1-w.2⟫| ∂(volume.restrict (ball 0 1)).prod (volume.restrict (ball 0 1))) := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g; ext x
  let k := g.toMeasurableEquiv.prodCongr g.toMeasurableEquiv
  have hp : g ⁻¹' ball (0:E) 1 = ball 0 1 := by simp
  have hg := g.measurePreserving.restrict_preimage (s := ball (0:E) 1) measurableSet_ball
  rw [hp] at hg
  have hk : MeasurePreserving k ((volume.restrict (ball (0:E) 1)).prod (volume.restrict (ball 0 1)))
      ((volume.restrict (ball (0:E) 1)).prod (volume.restrict (ball 0 1))) := hg.prod hg
  have H := hk.integral_comp' (fun w : E × E => |⟪g x,w.1-w.2⟫|)
  change (∫ w : E × E, |⟪g x,g w.1-g w.2⟫| ∂(volume.restrict (ball (0:E) 1)).prod (volume.restrict (ball 0 1))) = _ at H
  simp_rw [← g.map_sub,g.inner_map_map] at H
  exact H.symm

theorem ball_diff_I :
    Integrable (fun w : E × E => ‖w.1-w.2‖)
      ((volume.restrict (ball (0:E) 1)).prod (volume.restrict (ball 0 1))) := by
  let ν : Measure E := volume.restrict (ball 0 1)
  have h : IntegrableOn (fun y : E => ‖y‖) (ball 0 1) :=
    (continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ((h.comp_fst ν).add (h.comp_snd ν)).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
  simpa only [Real.norm_of_nonneg (norm_nonneg _),Pi.add_apply] using norm_sub_le w.1 w.2

theorem actual_four_ballMean :
    (∫ w : E4 × E4, dist w.1 w.2
      ∂(volume.restrict (ball (0:E4) 1)).prod (volume.restrict (ball 0 1))) /
      (volume : Measure E4).real (ball 0 1)^2 = fourMean := by
  obtain ⟨e,he⟩ : ∃ e:E3, ‖e‖=1 := by
    obtain ⟨x,hx⟩ := exists_ne (0:E3)
    exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx⟩
  let ν : Measure E4 := volume.restrict (ball 0 1)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let V := (volume : Measure E4).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (by simp)) measure_ball_lt_top.ne
  let z : E4 × E4 → E4 := fun w => w.1-w.2
  have H := projected_norm_factor (ν.prod ν) z (by dsimp [z]; fun_prop) ball_diff_I ball_diff_radial e he
  rw [factor_spherical_length e he,actual_EU] at H
  have H' : (∫ w : E4 × E4, dist w.1.fst w.2.fst ∂ν.prod ν) =
    (8/(3*Real.pi)) * (∫ w : E4 × E4, dist w.1 w.2 ∂ν.prod ν) := by
    simpa only [dist_eq_norm,z,WithLp.sub_fst] using H
  have hi : Integrable (fun w : E4 × E4 => dist w.1.fst w.2.fst) (ν.prod ν) := by
    refine ball_diff_I.mono' (by fun_prop) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    simpa only [dist_eq_norm,z,WithLp.sub_fst] using fst_norm_le (z w)
  rw [integral_prod _ hi] at H'
  have hrow (x : E4) :
      (∫ y in ball (0:E4) 1, dist x.fst y.fst) = V*row ‖x.fst‖ := by
    rw [projectedBall_mean3 _ E3_kernel]
    have K := normalized_radial_slice (fun s => mean3 s ‖x.fst‖)
      (continuous_mean3_radius (norm_nonneg _))
    exact ((div_eq_iff hV.ne').mp K).trans (mul_comm _ _)
  change (∫ x in ball (0:E4) 1, ∫ y in ball (0:E4) 1, dist x.fst y.fst) = _ at H'
  simp_rw [hrow,integral_const_mul] at H'
  have hI := hi.integral_prod_left
  change Integrable (fun x : E4 => ∫ y in ball (0:E4) 1, dist x.fst y.fst) ν at hI
  simp_rw [hrow] at hI
  have hirow : IntegrableOn (fun x : E4 => row ‖x.fst‖) (ball 0 1) := by
    have H := hI.const_mul V⁻¹
    have hh : (fun x : E4 => V⁻¹*(V*row ‖x.fst‖)) = fun x => row ‖x.fst‖ := by
      funext x; rw [← mul_assoc,inv_mul_cancel₀ hV.ne',one_mul]
    exact hh ▸ H
  have K := normalized_radial_slice_general row hirow
  rw [FourPairIntegral.density_row] at K
  have K' := (div_eq_iff hV.ne').mp K
  change (∫ x in ball (0:E4) 1, row ‖x.fst‖) = (8/(3*Real.pi))*fourMean*V at K'
  rw [K'] at H'
  change (∫ w : E4 × E4, dist w.1 w.2 ∂ν.prod ν)/V^2 = _
  apply (div_eq_iff (pow_ne_zero _ hV.ne')).mpr
  have hn : (8/(3*Real.pi)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  nlinarith only [H']

#print axioms actual_four_ballMean
end DistanceVariance.FourMeanActual
