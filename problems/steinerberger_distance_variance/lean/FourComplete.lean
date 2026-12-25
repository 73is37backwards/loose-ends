module

public import problems.steinerberger_distance_variance.lean.ActualFourProjection
public import problems.steinerberger_distance_variance.lean.UnitBallCore
public import problems.steinerberger_distance_variance.lean.DimensionKernel
public import problems.steinerberger_distance_variance.lean.FourBall
public import problems.steinerberger_distance_variance.lean.LowDimComplete
public import problems.steinerberger_distance_variance.lean.BallBoundaryEnergy

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction Module
open scoped ENNReal
abbrev E4pure := EuclideanSpace ℝ (Fin 4)

lemma ballPot_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] (d:ℕ) (hd:finrank ℝ E=d) (hd0:0<d) :
    ballPot3 (0:E) = (d:ℝ)/(d+1) := by
  unfold ballPot3
  simp_rw [dist_zero_left]
  change (∫ x in ball (0:E) 1, (fun r:ℝ=>r) ‖x‖)/_=_
  rw [radial_ball_integral (volume:Measure E) (fun r:ℝ=>r),hd]
  have h (s:ℝ) : s^(d-1)*id s=s^d := by rw [id_eq,←pow_succ]; congr 1; omega
  simp only [id_eq] at h; simp_rw [h]
  rw [integral_pow]
  have hv := standardBall_real_pos (E:=E)
  change 0<(volume:Measure E).real (ball (0:E) 1) at hv
  field_simp [hv.ne']; ring

set_option maxHeartbeats 1500000 in
/-- The four-dimensional unit-ball comparison, with just the three classical
sharp ball/chord values supplied by the published Gamma formulas (Lavault Thm 2(1)). -/
theorem four_ball_actual (S:Set E4pure) (hS:MeasurableSet S)
    (hvol : volume S=volume (standardBall (E:=E4pure)))
    (h2 : IntegrableOn (fun x:E4pure=>‖x‖^2) S volume) (hcenter : ∫ x in S,x=0)
    (u:E4pure) (hu:‖u‖=1)
    (hb : avgD (ballMeasure.restrict (standardBall (E:=E4pure))) (ballMeasure.restrict standardBall)=fourMean)
    (h1 : ballPot3 u=9*fourMean/8) (hk : sphereChord u=fourChord)
    (hne : ¬ S=ᵐ[(volume:Measure E4pure)] standardBall) :
    varD (cond volume (standardBall (E:=E4pure))) < varD (cond volume S) := by
  let μ : Measure E4pure := ballMeasure
  have hn := standardBall_nonzero (E:=E4pure)
  have hf := standardBall_finite (E:=E4pure)
  have : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hn)
  have hs1 : μ S=1 := ballMeasure_mass S hvol
  have hb1 : μ (ball (0:E4pure) 1)=1 := ballMeasure_mass standardBall rfl
  have hi : IntegrableOn (fun x:E4pure=>‖x‖^2) S μ := by
    change Integrable (fun x:E4pure=>‖x‖^2) (ballMeasure.restrict S)
    rw [ballMeasure,Measure.restrict_smul]
    exact h2.smul_measure (ENNReal.inv_ne_top.mpr hn)
  have hc : ∫ x in S,x ∂μ =0 := by
    change ∫ x in S,x ∂ballMeasure=0
    rw [ballMeasure,Measure.restrict_smul,integral_smul_measure,hcenter,smul_zero]
  have hneμ : ¬ S=ᵐ[μ] ball (0:E4pure) 1 := by
    change ¬ S =ᵐ[ballMeasure] standardBall
    simpa only [ballMeasure,Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr hf)] using hne
  let G := fun t:ℝ=>ballPot3 (Real.sqrt t • u)
  have hK := spherical_concavity_all 4 (by norm_num)
  have hG := standardBallG_concave u hu hK
  have hthird : 691/720≤G (1/3) := by
    have H := ActualFourProjection.quartic_four_general_at_third (E:=E4pure) finrank_euclideanSpace_fin u hu
    change (691:ℝ)/720≤potential (cond volume (standardBall (E:=E4pure))) (Real.sqrt (1/3) • u) at H
    rw [←ballMeasure_law standardBall rfl,ballMeasure_potential] at H; exact H
  have hco := normalized_coarse S hS (hvol.trans_ne hn) (hvol.trans_ne hf) h2 u hu hK
  rw [hk,← ballMeasure_law S hvol] at hco
  have hbmo := ballMeasure_second (E:=E4pure) 4 finrank_euclideanSpace_fin (by norm_num)
  norm_num at hbmo
  have hg0 : G 0=4/5 := by dsimp [G]; rw [Real.sqrt_zero,zero_smul,ballPot_zero 4 finrank_euclideanSpace_fin (by norm_num)]; norm_num
  have hg1 : G 1=9*fourMean/8 := by dsimp [G]; rw [Real.sqrt_one,one_smul,h1]
  have H := four_ball_strict μ finrank_euclideanSpace_fin S hS hs1 hb1 hi hc (ballMeasure_center (E:=E4pure)) u hu hbmo hb G hG
    (standardBallG_radial u hu) hg0 hg1 hthird hco hneμ
  change varD (ballMeasure.restrict standardBall) < varD (ballMeasure.restrict S) at H
  simpa only [ballMeasure_law standardBall rfl,ballMeasure_law S hvol] using H

theorem four_unitStrict_from_moments (u:E4pure) (hu:‖u‖=1)
    (hb : avgD (ballMeasure.restrict (standardBall (E:=E4pure))) (ballMeasure.restrict standardBall)=fourMean)
    (h1 : ballPot3 u=9*fourMean/8) (hk : sphereChord u=fourChord) : UnitBallStrict E4pure := by
  intro S hs hm h2 h0 hn
  exact four_ball_actual S hs hm h2 h0 u hu hb h1 hk hn

lemma ballLaw_normalization {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    ballMeasure.restrict (standardBall (E:=E))=Cavity.ballLaw E := by
  have H : ball (0:E) 1 =ᵐ[(volume:Measure E)] closedBall 0 1 :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (by rw [Measure.addHaar_closedBall_eq_addHaar_ball]) measurableSet_ball.nullMeasurableSet (isCompact_closedBall (0:E) 1).measure_ne_top
  rw [ballMeasure_law standardBall rfl]; simp only [Cavity.ballLaw,standardBall,ProbabilityTheory.cond,measure_congr H,Measure.restrict_congr_set H]
lemma four_boundary_from_mean (u:E4pure) (hu:‖u‖=1)
    (hb : avgD (ballMeasure.restrict (standardBall (E:=E4pure))) (ballMeasure.restrict standardBall)=fourMean) :
    ballPot3 u=9*fourMean/8 := by
  have H:=Cavity.ballMean_eq_boundary u hu
  have p : Cavity.ballPot u=ballPot3 u := by rw [←ballMeasure_potential]; unfold Cavity.ballPot potential; rw [ballLaw_normalization]
  have b : Cavity.ballMean E4pure=fourMean := by
    rw [ballLaw_normalization] at hb; exact hb
  rw [b,p,show dimension E4pure=4 from finrank_euclideanSpace_fin] at H
  norm_num only [Nat.cast_ofNat] at H; linarith only [H]

theorem four_unitStrict_from_two_constants (u:E4pure) (hu:‖u‖=1)
    (hb : avgD (ballMeasure.restrict (standardBall (E:=E4pure))) (ballMeasure.restrict standardBall)=fourMean)
    (hk : sphereChord u=fourChord) : UnitBallStrict E4pure :=
  four_unitStrict_from_moments u hu hb (four_boundary_from_mean u hu hb) hk

theorem dimension_four_transfer {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (hd : finrank ℝ E=4) (H:UnitBallStrict E4pure) :
    UnitBallStrict E := by
  let g:E ≃ₗᵢ[ℝ] E4pure:=((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr
  exact isometry_unitStrict g H

#print axioms four_ball_actual
#print axioms four_unitStrict_from_moments
end DistanceVariance
