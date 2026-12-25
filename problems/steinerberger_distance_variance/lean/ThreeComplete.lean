module

public import problems.steinerberger_distance_variance.lean.UnitBallCore
public import problems.steinerberger_distance_variance.lean.Height3Law
public import problems.steinerberger_distance_variance.lean.TwoThreeBall

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- At fixed unit radius every centered Borel competitor of equal volume has strictly
larger distance variance unless it agrees a.e. with the ball. The only dimension input
is dim E=3; the kernel, moments, coarse bound and strictness are all proved. -/
theorem three_dimensional_ball_strict (hd : Module.finrank ℝ E=3)
    (S:Set E) (hS:MeasurableSet S) (hm:volume S=volume (standardBall (E:=E)))
    (h2:IntegrableOn (fun x:E=>‖x‖^2) S volume) (h0: (∫ x in S,x)=0)
    (hne:¬ S =ᵐ[(volume:Measure E)] standardBall) :
    normalizedDistanceVariance (standardBall (E:=E)) < normalizedDistanceVariance S := by
  obtain ⟨e,he⟩:=exists_ne (0:E)
  let u:=‖e‖⁻¹ • e
  have hu : ‖u‖=1:=by rw [show u=‖e‖⁻¹ • e from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_pos_iff.mpr he).ne']
  have K (y:E) (t:ℝ) : sphericalDistanceKernel y t = (volume:Measure E).toSphere.real univ * ProjectedKernel.mean3 ‖y‖ (Real.sqrt t) := by
    rw [DistanceVariance.Height3.three_sphericalDistanceKernel y hd,DistanceVariance.Height3.three_sphere_mass hd]
  have hK (y:E) : ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y) := by
    have H := (ProjectedKernel.squared_radius_concave (norm_nonneg y)).smul (c:=(volume:Measure E).toSphere.real univ) measureReal_nonneg
    convert H using 1; funext t; exact K y t
  let G:ℝ→ℝ:=fun t=>ballPot3 (Real.sqrt t • u)
  have he0 : G 0=3/4 := by simpa [G] using three_ball_potential hd u hu K 0 (by norm_num) (by norm_num)
  have he1 : G 1=6/5 := by
    have H:=three_ball_potential hd u hu K 1 (by norm_num) (by norm_num)
    change ballPot3 (Real.sqrt 1 • u)=_; rw [H]; norm_num
  have hm0 := standardBall_nonzero (E:=E); have hmT := standardBall_finite (E:=E)
  have hco := normalized_coarse S hS (hm.trans_ne hm0) (hm.trans_ne hmT) h2 u hu hK
  rw [DistanceVariance.Height3.three_sphereChord hd u hu,←ballMeasure_law S hm] at hco
  have hco' : (avgD (ballMeasure.restrict S) (ballMeasure.restrict S))^2 ≤ 16/9*(∫ x in S,‖x‖^2 ∂ballMeasure) := by linarith only [hco]
  have hs2 : IntegrableOn (fun x:E=>‖x‖^2) S ballMeasure := by
    unfold IntegrableOn; rw [ballMeasure,Measure.restrict_smul]; exact h2.smul_measure (ENNReal.inv_ne_top.mpr hm0)
  have hs0 : (∫ x in S,x ∂ballMeasure)=0 := by rw [ballMeasure,Measure.restrict_smul,integral_smul_measure,h0,smul_zero]
  have hsne : ¬ S =ᵐ[ballMeasure] standardBall := by simpa only [ballMeasure,Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr hmT)] using hne
  have hb : avgD (ballMeasure.restrict (standardBall (E:=E))) (ballMeasure.restrict standardBall)=36/35 :=
    ballMeasure_mean.trans (three_ball_mean hd u hu K)
  have hbm : (∫ x in standardBall (E:=E),‖x‖^2 ∂ballMeasure)=3/5 := by convert ballMeasure_second 3 hd (by decide) using 1; norm_num
  have H := three_ball_strict ballMeasure S hS (ballMeasure_mass S hm) (ballMeasure_mass standardBall rfl) hs2 hs0 ballMeasure_center u hu hbm hb G (standardBallG_radial u hu) (standardBallG_concave u hu hK) he0 he1 hco' hsne
  change varD (ballMeasure.restrict standardBall) < varD (ballMeasure.restrict S) at H
  rw [ballMeasure_law S hm,ballMeasure_law standardBall rfl] at H
  exact H

#print axioms three_dimensional_ball_strict
end DistanceVariance
