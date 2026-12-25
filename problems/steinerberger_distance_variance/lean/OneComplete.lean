module

public import problems.steinerberger_distance_variance.lean.LowDimComplete
public import problems.steinerberger_distance_variance.lean.ScalarGini

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction
open scoped ENNReal

theorem real_unit_ball_interval : standardBall (E:=ℝ)=Ioo (-1:ℝ) 1 := by
  ext x
  simp only [standardBall,mem_ball,Real.dist_eq,sub_zero,mem_Ioo]
  exact abs_lt

lemma real_unit_ball_mass : (volume : Measure ℝ) standardBall=2 := by
  rw [real_unit_ball_interval,Real.volume_Ioo]; norm_num

lemma real_ball_potential_exact (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
    (∫ y in standardBall (E:=ℝ), dist x y ∂ballMeasure) = (x^2+1)/2 := by
  rw [ballMeasure_int,real_unit_ball_interval,Real.volume_real_Ioo]
  have H : (∫ y in Ioo (-1:ℝ) 1, dist x y) = ∫ y in (-1:ℝ)..1, dist x y := by
    rw [intervalIntegral.integral_of_le (by norm_num),Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [H]
  have I : ∀ a b:ℝ, IntervalIntegrable (fun y:ℝ=>dist x y) volume a b :=
    fun a b => (continuous_const.dist continuous_id).intervalIntegrable a b
  rw [←intervalIntegral.integral_add_adjacent_intervals (I (-1) x) (I x 1)]
  have hleft : (∫ y in (-1:ℝ)..x, dist x y) = ∫ y in (-1:ℝ)..x, x-y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.2)]
  have hright : (∫ y in x..(1:ℝ), dist x y) = ∫ y in x..(1:ℝ), y-x := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy.1)]
    ring
  rw [hleft,hright]
  have H1 := intervalIntegral.integral_sub ((continuous_const (y:=x)).intervalIntegrable (μ:=volume) (-1:ℝ) x) ((continuous_id (X:=ℝ)).intervalIntegrable (μ:=volume) (-1:ℝ) x)
  have H2 := intervalIntegral.integral_sub ((continuous_id (X:=ℝ)).intervalIntegrable (μ:=volume) x 1) ((continuous_const (y:=x)).intervalIntegrable (μ:=volume) x 1)
  simp only [id_eq] at H1 H2
  rw [H1,H2]
  simp [integral_id]
  ring

lemma real_ball_mean_exact :
    avgD (ballMeasure.restrict (standardBall (E:=ℝ))) (ballMeasure.restrict standardBall)=2/3 := by
  change (∫ x in standardBall (E:=ℝ), ∫ y in standardBall (E:=ℝ),dist x y ∂ballMeasure ∂ballMeasure)=_
  rw [setIntegral_congr_fun (show MeasurableSet (standardBall (E:=ℝ)) from measurableSet_ball) (fun x hx=> real_ball_potential_exact x (by
    rw [real_unit_ball_interval] at hx; exact Ioo_subset_Icc_self hx))]
  rw [ballMeasure_int,real_unit_ball_interval,Real.volume_real_Ioo,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_div]
  have H := intervalIntegral.integral_add ((continuous_id.pow 2).intervalIntegrable (μ:=volume) (-1:ℝ) 1) ((continuous_const (y:=(1:ℝ))).intervalIntegrable (μ:=volume) (-1) 1)
  simp only [Pi.pow_apply,id_eq] at H
  rw [H,integral_pow]
  norm_num

theorem real_interval_unitStrict : UnitBallStrict ℝ := by
  intro S hs hm h2 h0 hne
  let μ := ballMeasure (E:=ℝ)
  let B := standardBall (E:=ℝ)
  have hμ : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume (ENNReal.inv_ne_zero.mpr standardBall_finite) (ENNReal.inv_ne_top.mpr standardBall_nonzero)
  have hmassS : μ S=1 := ballMeasure_mass S hm
  have hmassB : μ B=1 := ballMeasure_mass B rfl
  let ρ := μ.restrict S
  let ν := μ.restrict B
  let _ : IsProbabilityMeasure ρ := ⟨by simp [ρ,hmassS]⟩
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν,hmassB]⟩
  have hi : Integrable (fun x:ℝ=>‖x‖^2) ρ := by
    dsimp [ρ,μ,ballMeasure]; rw [Measure.restrict_smul]
    exact h2.smul_measure (ENNReal.inv_ne_top.mpr standardBall_nonzero)
  have hbi : Integrable (fun x:ℝ=>‖x‖^2) ν :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℝ) 1) |>.mono_set ball_subset_closedBall
  have hc : ∫ x:ℝ,x ∂ρ=0 := by
    dsimp [ρ,μ,ballMeasure]; rw [Measure.restrict_smul,integral_smul_measure,h0,smul_zero]
  have hbc : ∫ x:ℝ,x ∂ν=0 := ballMeasure_center
  have hb : ∫ x:ℝ, ‖x‖^2 ∂ν=1/3 := by
    change (∫ x in standardBall (E:=ℝ),‖x‖^2 ∂ballMeasure)=1/3
    rw [ballMeasure_second 1 (Module.finrank_self ℝ) (by decide)]
    norm_num
  have V1 := centered_pair_variance ρ hi hc
  have V2 := centered_pair_variance ν hbi hbc
  change varD ρ = 2*(∫ x:ℝ,‖x‖^2 ∂ρ)-(avgD ρ ρ)^2 at V1
  change varD ν = 2*(∫ x:ℝ,‖x‖^2 ∂ν)-(avgD ν ν)^2 at V2
  rw [hb,show avgD ν ν=2/3 from real_ball_mean_exact] at V2
  have hfirst : Integrable (fun x:ℝ=>x-0) ρ := by
    simpa using (memLp_two_iff_integrable_sq_norm (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>x) ρ)).mpr hi |>.integrable (by norm_num)
  have hsq : Integrable (fun x:ℝ=>(x-0)^2) ρ := by simpa [Real.norm_eq_abs,sq_abs] using hi
  have Hg := ScalarGini.gini_sq_le ρ 0 hfirst hsq
  have hdist : (∫ p:ℝ×ℝ, |p.1-p.2| ∂ρ.prod ρ)=avgD ρ ρ := by
    rw [avgD]
    simp_rw [Real.dist_eq]
    apply integral_prod
    exact (((hfirst.add (integrable_const 0)).comp_fst ρ).sub ((hfirst.add (integrable_const 0)).comp_snd ρ)).norm.congr (ae_of_all _ fun p=>by simp)
  rw [hdist] at Hg
  simp only [sub_zero] at Hg
  have hnorm : (∫ x:ℝ,x^2 ∂ρ) = ∫ x:ℝ,‖x‖^2 ∂ρ := by simp [Real.norm_eq_abs,sq_abs]
  rw [hnorm] at Hg
  have hClosed : (closedBall (0:ℝ) 1 : Set ℝ) =ᵐ[μ] B := by
    dsimp [μ,B,ballMeasure]; apply Measure.smul_absolutelyContinuous.ae_le
    rw [real_unit_ball_interval,Real.closedBall_eq_Icc]
    norm_num
    exact Ioc_ae_eq_Icc.symm.trans Ioo_ae_eq_Ioc.symm
  have hcm : μ (closedBall (0:ℝ) 1) = μ B := measure_congr hClosed
  have hC := ball_second_comparison μ S hs zero_lt_one (hmassS.trans (hmassB.symm.trans hcm.symm)) hi
  have hMe : (∫ x in closedBall (0:ℝ) 1,‖x‖^2 ∂μ)=∫ x:ℝ,‖x‖^2 ∂ν := by
    rw [setIntegral_congr_set hClosed]
  rw [hMe,hb] at hC
  have hstrict : 1/3 < ∫ x:ℝ,‖x‖^2 ∂ρ := by
    refine lt_of_le_of_ne hC.1 ?_
    intro heq
    have H := (hC.2 heq).trans hClosed
    apply hne
    simpa only [μ,B,ballMeasure,Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr standardBall_finite)] using H
  have H : varD ν < varD ρ := by rw [V1,V2]; nlinarith only [Hg,hstrict]
  change varD (cond volume B) < varD (cond volume S)
  rw [←ballMeasure_law B rfl,←ballMeasure_law S hm]
  exact H

theorem one_dimensional_unitStrict {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (hd:Module.finrank ℝ E=1) : UnitBallStrict E := by
  let g:E ≃ₗᵢ[ℝ] ℝ := ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr.trans (((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))).repr.symm)
  exact isometry_unitStrict g real_interval_unitStrict

end DistanceVariance
#print axioms DistanceVariance.real_interval_unitStrict
#print axioms DistanceVariance.one_dimensional_unitStrict
