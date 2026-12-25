module

public import problems.steinerberger_distance_variance.lean.ProjectedBallLaw
public import problems.steinerberger_distance_variance.lean.SphereProjectionIdentity
public import problems.steinerberger_distance_variance.lean.Height3Law
public import Mathlib.Probability.ConditionalProbability

@[expose] public section


noncomputable section
namespace DistanceVariance.ActualFourProjection
open Set MeasureTheory Metric Function AngularProjection ProjectionNormFactor SphereProjectionIdentity
open ProjectedBallLaw ProjectedKernel FourProjection
open scoped RealInnerProductSpace

/-- Continuity of the radial 3D kernel, also at zero. -/
theorem continuous_mean3_radius {a : ℝ} (ha : 0 ≤ a) : Continuous (fun s => mean3 s a) := by
  obtain rfl|ha := eq_or_lt_of_le ha
  · have H : (fun s : ℝ => mean3 s 0) = fun s => max s 0 := by
      funext s; by_cases h : 0 ≤ s
      · simp [mean3,h]
      · simp [mean3,h,max_eq_right (le_of_not_ge h)]
    rw [H]; fun_prop
  unfold mean3
  apply continuous_if_le continuous_const continuous_id
  · apply ContinuousOn.add continuousOn_id
    exact continuousOn_const.div ((show Continuous (fun s : ℝ => 3*s) from continuous_const.mul continuous_id).continuousOn) (fun s hs => by
      have h : a ≤ s := hs
      change (3:ℝ)*s≠0
      exact mul_ne_zero (by norm_num) (ha.trans_le h).ne')
  · fun_prop
  · intro s hs
    change a=s at hs
    subst s; rfl

/-- An exact projection identity for the sphere--ball joint integral. -/
theorem sphere_ball_projection (e : E3) (he : ‖e‖=1) (t : ℝ)
    (h3 : ∀ (y : E3) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure E3).toSphere.real univ * mean3 ‖y‖ a) :
    factor (G:=ℝ) e * (∫ w : UnitSphere E4 × E4, dist (Real.sqrt t • (w.1:E4)) w.2
      ∂(volume : Measure E4).toSphere.prod (volume.restrict (ball 0 1))) =
    ∫ u : UnitSphere E4, (∫ y in ball (0:E4) 1, mean3 ‖y.fst‖ (Real.sqrt t*‖(u:E4).fst‖))
      ∂(volume : Measure E4).toSphere := by
  let μ := (volume : Measure E4).toSphere
  let ν : Measure E4 := volume.restrict (ball 0 1)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let z : UnitSphere E4 × E4 → E4 := fun w => Real.sqrt t • (w.1:E4)-w.2
  have H := projected_norm_factor (μ.prod ν) z (by dsimp [z]; fun_prop)
    (sphere_ball_diff_I (Real.sqrt t)) (sphere_ball_diff_radial (Real.sqrt t)) e he
  have H' : (∫ w : UnitSphere E4 × E4, dist (Real.sqrt t • (w.1:E4).fst) w.2.fst ∂μ.prod ν) =
    factor (G:=ℝ) e * (∫ w : UnitSphere E4 × E4, dist (Real.sqrt t • (w.1:E4)) w.2 ∂μ.prod ν) := by
    simpa only [dist_eq_norm,z,WithLp.sub_fst,WithLp.smul_fst] using H
  change factor (G:=ℝ) e * (∫ w : UnitSphere E4 × E4, dist (Real.sqrt t • (w.1:E4)) w.2 ∂μ.prod ν)=_
  rw [← H']
  have hi : Integrable (fun w : UnitSphere E4 × E4 => dist (Real.sqrt t • (w.1:E4).fst) w.2.fst)
      (μ.prod ν) := by
    refine (sphere_ball_diff_I (Real.sqrt t)).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    simpa only [dist_eq_norm,z,WithLp.sub_fst,WithLp.smul_fst] using fst_norm_le (z w)
  rw [integral_prod _ hi]
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  change (∫ y in ball (0:E4) 1, dist (Real.sqrt t • (u:E4).fst) y.fst) = _
  rw [projectedBall_mean3 _ h3, norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The factor on the left is precisely the uniform four-sphere projection
length E U, with all constants and measures explicitly normalized. -/
theorem actual_projection_row (e : E3) (he : ‖e‖=1) (t : ℝ)
    (h3 : ∀ (y : E3) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure E3).toSphere.real univ * mean3 ‖y‖ a) :
    (8/(3*Real.pi)) * ((volume : Measure E4).toSphere.real univ) *
      shellPot (E:=E4) 0 1 (Real.sqrt t • inl (G:=ℝ) e) =
      volume.real (ball (0:E4) 1) * (∫ u : UnitSphere E4, row (Real.sqrt t*‖(u:E4).fst‖)
        ∂(volume : Measure E4).toSphere) := by
  let σ := (volume : Measure E4).toSphere
  let ν : Measure E4 := volume.restrict (ball 0 1)
  have H := sphere_ball_projection e he t h3
  rw [factor_spherical_length e he,actual_EU] at H
  have hI : Integrable (fun w : UnitSphere E4 × E4 => dist (Real.sqrt t • (w.1:E4)) w.2) (σ.prod ν) := by
    simpa [dist_eq_norm] using sphere_ball_diff_I (E:=E4) (Real.sqrt t)
  rw [integral_prod _ hI] at H
  have hrad : IsRadial (fun x : E4 => ∫ y in ball (0:E4) 1, dist x y) := by
    apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
    intro g; ext x
    have hp : g ⁻¹' ball (0:E4) 1 = ball 0 1 := by simp
    have H := g.measurePreserving.setIntegral_preimage_emb g.toMeasurableEquiv.measurableEmbedding
      (fun y : E4 => dist (g x) y) (ball 0 1)
    rw [hp] at H
    simpa only [comp_apply,g.dist_map] using H.symm
  have hrad' (u : UnitSphere E4) :
      (∫ y in ball (0:E4) 1, dist (Real.sqrt t • (u:E4)) y) =
      ∫ y in ball (0:E4) 1, dist (Real.sqrt t • inl (G:=ℝ) e) y :=
    hrad (by simp [norm_smul,inl_norm,he])
  change (8/(3*Real.pi))*(∫ u : UnitSphere E4, (∫ y in ball (0:E4) 1, dist (Real.sqrt t • (u:E4)) y) ∂σ) = _ at H
  simp_rw [hrad',integral_const,smul_eq_mul] at H
  rw [← mul_assoc] at H
  have hrow (u : UnitSphere E4) :
      (∫ y in ball (0:E4) 1, mean3 ‖y.fst‖ (Real.sqrt t*‖(u:E4).fst‖)) =
        volume.real (ball (0:E4) 1) * row (Real.sqrt t*‖(u:E4).fst‖) := by
    have ha : 0 ≤ Real.sqrt t*‖(u:E4).fst‖ := by positivity
    have H := normalized_radial_slice (fun s => mean3 s (Real.sqrt t*‖(u:E4).fst‖)) (continuous_mean3_radius ha)
    have hV : 0 < (volume : Measure E4).real (ball 0 1) :=
      ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (by simp)) measure_ball_lt_top.ne
    rw [row]
    exact ((div_eq_iff hV.ne').mp H).trans (mul_comm _ _)
  simp_rw [hrow,integral_const_mul] at H
  have hball : radialBand (E:=E4) 0 1 = closedBall 0 1 := by
    ext x; simp [radialBand,mem_closedBall,dist_zero_right,sq_le_one_iff_abs_le_one,abs_norm]
  have hae : ball (0:E4) 1 =ᵐ[(volume : Measure E4)] closedBall 0 1 := ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (by rw [Measure.addHaar_closedBall_eq_addHaar_ball]) measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [setIntegral_congr_set hae] at H
  simpa only [shellPot,hball] using H

private theorem averaged_row_lower {A : Type*} [MeasurableSpace A] (σ : Measure A) [IsFiniteMeasure σ]
    (U : A → ℝ) (hU : Measurable U) (hU0 : ∀u, 0 ≤ U u) (hU1 : ∀u, U u ≤ 1)
    (C : ℝ) (hC : σ.real univ=C) (H2 : (∫u,U u^2 ∂σ)=C*(3/4))
    (H4 : (∫u,U u^4 ∂σ)=C*(5/8)) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : Integrable (fun u => row (Real.sqrt t*U u)) σ) :
    (8/(3*Real.pi))*C*(4/5+t/2-t^2/16) ≤ ∫u, row (Real.sqrt t*U u) ∂σ := by
  let p2 := (t/3)*(16/(3*Real.pi))
  let p4 := (16/Real.pi)*t^2/60
  let c0 := 32/(15*Real.pi)
  let f0 : A → ℝ := fun _ => c0
  let f2 : A → ℝ := fun u => p2*U u^2
  let f4 : A → ℝ := fun u => p4*U u^4
  have i (k : ℕ) : Integrable (fun u => U u^k) σ := by
    refine (integrable_const (1:ℝ)).mono' (hU.pow_const k).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hU0 u) _)]
    exact pow_le_one₀ (hU0 u) (hU1 u)
  have i0 : Integrable f0 σ := integrable_const c0
  have i2 : Integrable f2 σ := (i 2).const_mul p2
  have i4 : Integrable f4 σ := (i 4).const_mul p4
  have H := integral_mono ((i0.add i2).sub i4) hf (fun u => by
    have ha : 0 ≤ Real.sqrt t*U u := mul_nonneg (Real.sqrt_nonneg _) (hU0 u)
    have hb : Real.sqrt t*U u ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ht1) (hU0 u)).trans (by simpa using hU1 u)
    have H := row_lower ha hb
    rw [mul_pow,Real.sq_sqrt ht,mul_pow,show Real.sqrt t^4=t^2 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt ht]] at H
    change c0+p2*U u^2-p4*U u^4 ≤ row (Real.sqrt t*U u)
    rw [show c0+p2*U u^2-p4*U u^4 =
      32/(15*Real.pi)+(t*U u^2/3)*(16/(3*Real.pi))-(16/Real.pi)*(t^2*U u^4)/60 by
      dsimp [c0,p2,p4]; ring]
    exact H)
  change (∫ u, (f0+f2) u-f4 u ∂σ) ≤ _ at H
  rw [MeasureTheory.integral_sub (i0.add i2) i4] at H
  change (∫ u, f0 u+f2 u ∂σ)-(∫ u,f4 u ∂σ) ≤ _ at H
  rw [MeasureTheory.integral_add i0 i2] at H
  dsimp only [f0,f2,f4] at H
  rw [integral_const,smul_eq_mul,hC,integral_const_mul,integral_const_mul,H2,H4] at H
  have hh : C*c0+p2*(C*(3/4))-p4*(C*(5/8)) =
      (8/(3*Real.pi))*C*(4/5+t/2-t^2/16) := by
    dsimp [c0,p2,p4]
    field_simp [Real.pi_ne_zero]
    ring
  exact hh ▸ H

set_option maxHeartbeats 1200000 in
/-- The actual normalized four-ball potential satisfies the quartic inequality
needed in the global proof. All radial moments and all projection factors are
computed from the actual Euclidean Lebesgue and Haar sphere measures. -/
theorem actual_quartic_lower (e : E3) (he : ‖e‖=1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h3 : ∀ (y : E3) (a : ℝ), 0 ≤ a →
      sphericalDistanceKernel y (a^2) = (volume : Measure E3).toSphere.real univ * mean3 ‖y‖ a) :
    4/5+t/2-t^2/16 ≤ shellPot (E:=E4) 0 1 (Real.sqrt t • inl (G:=ℝ) e) /
      volume.real (ball (0:E4) 1) := by
  let σ := (volume : Measure E4).toSphere
  let ν : Measure E4 := volume.restrict (ball 0 1)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let V := (volume : Measure E4).real (ball 0 1)
  let C := σ.real univ
  have hV : 0 < V := ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (by simp)) measure_ball_lt_top.ne
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  have hC : 0 < C := measureReal_univ_pos
  let U : UnitSphere E4 → ℝ := fun u => ‖(u:E4).fst‖
  let f : UnitSphere E4 → ℝ := fun u => row (Real.sqrt t*U u)
  have hI : Integrable (fun w : UnitSphere E4 × E4 =>
      dist (Real.sqrt t • (w.1:E4).fst) w.2.fst) (σ.prod ν) := by
    refine (sphere_ball_diff_I (Real.sqrt t)).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    simpa only [dist_eq_norm,WithLp.sub_fst,WithLp.smul_fst] using
      fst_norm_le (Real.sqrt t • (w.1:E4)-w.2)
  have hrow (u : UnitSphere E4) :
      (∫ y in ball (0:E4) 1, dist (Real.sqrt t • (u:E4).fst) y.fst) = V*f u := by
    rw [projectedBall_mean3 _ h3,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have H := normalized_radial_slice (fun s => mean3 s (Real.sqrt t*U u))
      (continuous_mean3_radius (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    change _ = V*row (Real.sqrt t*U u)
    exact ((div_eq_iff hV.ne').mp H).trans (mul_comm _ _)
  have hII := hI.integral_prod_left
  change Integrable (fun u : UnitSphere E4 => ∫ y in ball (0:E4) 1,
    dist (Real.sqrt t • (u:E4).fst) y.fst) σ at hII
  simp_rw [hrow] at hII
  have hf : Integrable f σ := by
    have H := hII.const_mul V⁻¹
    have hh : (fun u => V⁻¹*(V*f u)) = f := by funext u; rw [← mul_assoc,inv_mul_cancel₀ hV.ne',one_mul]
    exact hh ▸ H
  have hU : Continuous U := by dsimp [U]; fun_prop
  have hU1 (u : UnitSphere E4) : U u ≤ 1 := by simpa [U] using fst_norm_le (u:E4)
  have hU0 (u : UnitSphere E4) : 0 ≤ U u := norm_nonneg _
  have H2 : (∫ u, U u^2 ∂σ)=C*(3/4) := by
    exact ((div_eq_iff hC.ne').mp actual_EU2).trans (mul_comm _ _)
  have H4 : (∫ u, U u^4 ∂σ)=C*(5/8) := by
    exact ((div_eq_iff hC.ne').mp actual_EU4).trans (mul_comm _ _)
  have H := averaged_row_lower σ U hU.measurable hU0 hU1 C rfl H2 H4 t ht ht1 hf
  have H' := actual_projection_row e he t h3
  change (8/(3*Real.pi))*C*shellPot (E:=E4) 0 1 (Real.sqrt t • inl (G:=ℝ) e) = V*(∫ u, f u ∂σ) at H'
  have H'' := mul_le_mul_of_nonneg_left H hV.le
  change V*((8/(3*Real.pi))*C*(4/5+t/2-t^2/16)) ≤ V*(∫ u, f u ∂σ) at H''
  rw [← H'] at H''
  change _ ≤ _/V
  apply (le_div_iff₀ hV).mpr
  apply (le_of_mul_le_mul_left _ (mul_pos (by positivity : 0 < 8/(3*Real.pi)) hC))
  nlinarith only [H'']

theorem E3_kernel (y : E3) (a : ℝ) (ha : 0 ≤ a) :
    sphericalDistanceKernel y (a^2) = (volume : Measure E3).toSphere.real univ * mean3 ‖y‖ a := by
  rw [DistanceVariance.Height3.three_sphericalDistanceKernel y finrank_euclideanSpace_fin,
    DistanceVariance.Height3.three_sphere_mass (E:=E3) finrank_euclideanSpace_fin,Real.sqrt_sq ha]

theorem quartic_four (e : E4) (he : ‖e‖=1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    4/5+t/2-t^2/16 ≤ shellPot (E:=E4) 0 1 (Real.sqrt t • e) /
      volume.real (ball (0:E4) 1) := by
  obtain ⟨j,hj⟩ : ∃ j : E3, ‖j‖=1 := by
    obtain ⟨x,hx⟩ := exists_ne (0:E3)
    exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx⟩
  have H := actual_quartic_lower j hj ht ht1 E3_kernel
  rwa [shellPot_radial 0 1 (by simp [norm_smul,inl_norm,hj,he] :
    ‖Real.sqrt t • inl (G:=ℝ) j‖ = ‖Real.sqrt t • e‖)] at H

theorem quartic_four_at_third (e : E4) (he : ‖e‖=1) :
    (691:ℝ)/720 ≤ shellPot (E:=E4) 0 1 (Real.sqrt (1/3) • e) /
      volume.real (ball (0:E4) 1) := by
  have H := quartic_four e he (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1:ℝ)/3≤1)
  norm_num at H ⊢
  exact H

section Transfer
open ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

lemma dim_E4 : Module.finrank ℝ E4=4 := by
  rw [(WithLp.linearEquiv 2 ℝ (E3 × ℝ)).finrank_eq,Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]

def iso4 (hd : Module.finrank ℝ E=4) : E ≃ₗᵢ[ℝ] E4 :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr (hd.trans dim_E4.symm))).repr.trans
    ((stdOrthonormalBasis ℝ E4).repr.symm)

theorem quartic_four_general (hd : Module.finrank ℝ E=4) (e : E) (he : ‖e‖=1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    4/5+t/2-t^2/16 ≤ ∫ y, dist (Real.sqrt t • e) y ∂cond volume (ball 0 1) := by
  let g := iso4 hd
  have H := quartic_four (g e) (by rwa [g.norm_map]) ht ht1
  have hB : radialBand (E:=E4) 0 1 = closedBall 0 1 := by
    ext x; simp [radialBand,mem_closedBall,dist_zero_right,sq_le_one_iff_abs_le_one,abs_norm]
  have hae : ball (0:E4) 1 =ᵐ[(volume : Measure E4)] closedBall 0 1 :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (by rw [Measure.addHaar_closedBall_eq_addHaar_ball]) measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [shellPot,hB,setIntegral_congr_set hae.symm] at H
  have hp : g ⁻¹' ball (0:E4) 1 = ball (0:E) 1 := by simp
  have K := g.measurePreserving.setIntegral_preimage_emb g.toMeasurableEquiv.measurableEmbedding
    (fun y : E4 => dist (Real.sqrt t • g e) y) (ball 0 1)
  rw [hp] at K
  change (∫ x in ball (0:E) 1, dist (Real.sqrt t • g e) (g x)) = _ at K
  simp_rw [← g.map_smul,g.dist_map] at K
  rw [g.map_smul] at K
  have hv := g.measurePreserving.measure_preimage_emb g.toMeasurableEquiv.measurableEmbedding (ball 0 1)
  rw [hp] at hv
  have hv' : (volume : Measure E4).real (ball 0 1)=(volume : Measure E).real (ball 0 1) :=
    congrArg ENNReal.toReal hv.symm
  rw [← K,hv'] at H
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← div_eq_inv_mul]
  exact H

theorem quartic_four_general_at_third (hd : Module.finrank ℝ E=4) (e : E) (he : ‖e‖=1) :
    (691:ℝ)/720 ≤ ∫ y, dist (Real.sqrt (1/3) • e) y ∂cond volume (ball 0 1) := by
  have H := quartic_four_general hd e he (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1:ℝ)/3≤1)
  norm_num at H ⊢
  exact H

end Transfer

#print axioms quartic_four_general_at_third
#print axioms quartic_four
#print axioms quartic_four_at_third
#print axioms actual_quartic_lower
#print axioms actual_projection_row
end DistanceVariance.ActualFourProjection
