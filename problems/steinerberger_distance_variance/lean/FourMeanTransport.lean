module

public import problems.steinerberger_distance_variance.lean.FourComplete
public import problems.steinerberger_distance_variance.lean.FourMeanActual

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction
open scoped ENNReal
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

def standardMean (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] := avgD (ballMeasure.restrict (standardBall (E:=E))) (ballMeasure.restrict standardBall)
lemma standardMean_as_product : standardMean E =
    (∫ p:E × E,dist p.1 p.2 ∂(volume.restrict (ball (0:E) 1)).prod (volume.restrict (ball 0 1))) /
      (volume:Measure E).real (ball (0:E) 1)^2 := by
  let μ:Measure E:=volume.restrict (ball 0 1)
  have : IsFiniteMeasure μ :=⟨by simp [μ,measure_ball_lt_top]⟩
  have hn : Integrable (fun x:E=>‖x‖) μ := (continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have hi : Integrable (fun p:E × E=>dist p.1 p.2) (μ.prod μ) := ((hn.comp_fst μ).add (hn.comp_snd μ)).mono' (by fun_prop)
      (ae_of_all _ fun p=>by simpa [dist_eq_norm] using norm_sub_le p.1 p.2)
  change standardMean E=(∫ p:E × E,dist p.1 p.2 ∂μ.prod μ)/_
  rw [integral_prod _ hi]; unfold standardMean avgD ballMeasure
  simp_rw [Measure.restrict_smul,integral_smul_measure,smul_eq_mul,integral_const_mul,ENNReal.toReal_inv]
  change ((volume:Measure E).real (ball (0:E) 1))⁻¹*(((volume:Measure E).real (ball (0:E) 1))⁻¹*(∫ x:E,∫ y:E,dist x y ∂μ ∂μ))=_
  ring
lemma standardMean_isometry (g:E ≃ₗᵢ[ℝ] F) : standardMean E=standardMean F := by
  have he:MeasurableEmbedding g:=g.toMeasurableEquiv.measurableEmbedding
  have hB : g '' standardBall (E:=E)=standardBall := by simp [standardBall]
  have hP : g ⁻¹' (standardBall (E:=F))=standardBall := by ext x; simp [standardBall,mem_ball]
  have hv:=g.measurePreserving.measure_preimage_emb he (standardBall (E:=F)); rw [hP] at hv
  have hp0:=g.measurePreserving.restrict_image_emb he (standardBall (E:=E)); rw [hB] at hp0
  have hp : MeasurePreserving g (ballMeasure.restrict standardBall) (ballMeasure.restrict standardBall) := by
    refine ⟨he.measurable,?_⟩; rw [ballMeasure_law standardBall rfl,ballMeasure_law standardBall rfl,ProbabilityTheory.cond,ProbabilityTheory.cond,hv,Measure.map_smul _ he.measurable.aemeasurable,hp0.map_eq]
  let μ:Measure E:=ballMeasure.restrict standardBall; let ν:Measure F:=ballMeasure.restrict standardBall
  have H := hp.integral_comp he (fun z:F=>∫ y:F,dist z y ∂ν)
  have row (x:E) : (∫ y:F,dist (g x) y ∂ν) = ∫ y:E,dist x y ∂μ := by
    have H:=hp.integral_comp he (fun y:F=>dist (g x) y); simpa only [g.dist_map] using H.symm
  change (∫ x:E,∫ y:F,dist (g x) y ∂ν ∂μ)=standardMean F at H
  simp_rw [row] at H; exact H

theorem standard_four_mean_of_split (h :
    (∫ w : ProjectedBallLaw.E4 × ProjectedBallLaw.E4,dist w.1 w.2
      ∂(volume.restrict (ball (0:ProjectedBallLaw.E4) 1)).prod (volume.restrict (ball 0 1))) /
        (volume:Measure ProjectedBallLaw.E4).real (ball (0:ProjectedBallLaw.E4) 1)^2 = fourMean) :
    standardMean E4pure=fourMean := by
  rw [standardMean_isometry (ActualFourProjection.iso4 (E:=E4pure) finrank_euclideanSpace_fin),standardMean_as_product,h]

theorem standard_four_mean : standardMean E4pure=fourMean :=
  standard_four_mean_of_split FourMeanActual.actual_four_ballMean

theorem standard_four_boundary (u:E4pure) (hu:‖u‖=1) :
    ballPot3 u=9*fourMean/8 := four_boundary_from_mean u hu standard_four_mean

theorem four_unitStrict_from_chord (u:E4pure) (hu:‖u‖=1) (hk:sphereChord u=fourChord) :
    UnitBallStrict E4pure := four_unitStrict_from_two_constants u hu standard_four_mean hk

#print axioms standard_four_mean
#print axioms standard_four_boundary
#print axioms four_unitStrict_from_chord
end DistanceVariance
