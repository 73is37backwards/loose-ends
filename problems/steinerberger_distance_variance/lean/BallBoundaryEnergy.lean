module

public import problems.steinerberger_distance_variance.lean.CavityGeometry

@[expose] public section

noncomputable section
namespace DistanceVariance.Cavity
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments ProbabilityTheory Filter
open scoped ENNReal Topology Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

lemma ball_abs_moment (k:ℕ) : (∫ x:E,‖x‖^k ∂ballLaw E) =
    (dimension E : ℝ) / ((dimension E:ℝ)+(k:ℝ)) := by
  let d:=dimension E
  have hd : 0<d := Module.finrank_pos
  have hd' : d+k≠0 := by omega
  have hv : unitvol (volume:Measure E)≠0 := (unitvol_pos volume).ne'
  have volB : (volume:Measure E).real (closedBall 0 1)=unitvol (volume:Measure E) :=
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume 0 1
  unfold ballLaw ProbabilityTheory.cond
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,← measureReal_def,volB,
    ←band_zero_eq_ball,band_power_integral volume 0 1 le_rfl zero_le_one]
  rw [zero_pow hd',one_pow]; field_simp [hv]; ring

lemma ballPot_zero : ballPot (0:E)=(dimension E:ℝ)/((dimension E:ℝ)+1) := by
  simpa [ballPot] using ball_abs_moment (E:=E) 1

omit [Nontrivial E] in
lemma unitBall_support : ∀ᵐ x:E ∂ballLaw E,x∈closedBall (0:E) 1 := by
  exact Measure.ae_smul_measure (ae_restrict_mem (μ:=(volume:Measure E)) measurableSet_closedBall) _

private lemma unitBall_sphere_null (r:ℝ) : (ballLaw E) (sphere 0 r)=0 := by
  simp only [ballLaw,ProbabilityTheory.cond,smul_apply,smul_eq_mul]
  have h : (volume:Measure E).restrict (closedBall 0 1) (sphere 0 r) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (μ:=(volume:Measure E)) (s:=closedBall 0 1) (sphere (0:E) r)).trans_eq (Measure.addHaar_sphere _ _ _))
  rw [h,mul_zero]

omit [Nontrivial E] in
lemma unitBall_norm_int : Integrable (fun x:E=>‖x‖) (ballLaw E) :=
  ((show Continuous (fun x:E=>‖x‖) by fun_prop).continuousOn.integrableOn_compact
    (μ:=(volume:Measure E)) (isCompact_closedBall (0:E) 1)).smul_measure (ENNReal.inv_ne_top.mpr unit_closed_volume_ne)

private lemma lower_triangle :
    ballMean E=2*∫x:E, ∫ y in closedBall (0:E) ‖x‖, dist x y ∂ballLaw E ∂ballLaw E := by
  let ρ:=ballLaw E
  let f: E×E→ℝ:=fun z=>dist z.1 z.2
  let T:Set (E×E):={z | ‖z.2‖≤‖z.1‖}
  have Tm:MeasurableSet T:=measurableSet_le (by fun_prop) (by fun_prop)
  have fI:Integrable f (ρ.prod ρ):=
    ((unitBall_norm_int.comp_fst ρ).add (unitBall_norm_int.comp_snd ρ)).mono' (by dsimp [f]; fun_prop)
      (ae_of_all _ fun z=>by simpa [f,dist_eq_norm] using norm_sub_le z.1 z.2)
  have noEq : ∀ᵐ z:E×E ∂ρ.prod ρ, ‖z.2‖ ≠ ‖z.1‖ := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl).mpr (ae_of_all _ fun x=>?_)
    have hh := measure_eq_zero_iff_ae_notMem.mp (unitBall_sphere_null (E:=E) ‖x‖)
    simpa [mem_sphere,dist_zero_right] using hh
  let k := T.indicator f
  have kI:Integrable k (ρ.prod ρ):=fI.indicator Tm
  have kS:Integrable (fun z:E×E=>k z.swap) (ρ.prod ρ) := kI.swap
  have eqpoint : f=ᵐ[ρ.prod ρ] fun z=>k z+k z.swap := by
    filter_upwards [noEq] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · have h1:z∈T:=h.le; have h2:z.swap∉T:=not_le.mpr h
      simp only [k,indicator_of_mem h1,indicator_of_notMem h2,add_zero]
    · have h1:z∉T:=not_le.mpr h; have h2:z.swap∈T:=h.le
      simp only [k,indicator_of_notMem h1,indicator_of_mem h2,zero_add,f,Prod.fst_swap,Prod.snd_swap,dist_comm]
  have H := integral_congr_ae eqpoint
  rw [integral_add kI kS,integral_prod_swap k,← two_mul,integral_prod _ fI,integral_prod _ kI] at H
  change (∫x:E, ∫y:E,dist x y ∂ρ ∂ρ)=_ at H
  rw [show ballMean E=(∫x:E, ∫y:E,dist x y ∂ρ ∂ρ) from rfl,H]
  congr 1; apply integral_congr_ae; apply ae_of_all; intro x
  change (∫ y:E,k (x,y) ∂ρ) = ∫ y in closedBall (0:E) ‖x‖,dist x y ∂ρ
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae; apply ae_of_all; intro y
  by_cases hh:‖y‖≤‖x‖
  · have h1 : (x,y)∈T:=hh
    have h2 : y∈closedBall (0:E) ‖x‖:=mem_closedBall_zero_iff.mpr hh
    simp [k,f,indicator_of_mem h1,indicator_of_mem h2]
  · have h1:(x,y)∉T:=hh
    have h2:y∉closedBall (0:E) ‖x‖:=fun h=>hh (mem_closedBall_zero_iff.mp h)
    simp [k,indicator_of_notMem h1,indicator_of_notMem h2]

omit [Nontrivial E] in
private lemma shrink_row (e:E) (he:‖e‖=1) (x:E) (hx:x∈closedBall (0:E) 1) :
    (∫ y in closedBall (0:E) ‖x‖,dist x y ∂ballLaw E)=‖x‖^(dimension E+1)*ballPot e := by
  let r:=‖x‖
  let B:=closedBall (0:E) 1
  let Br:=closedBall (0:E) r
  let d:=dimension E
  have hr1:r≤1:=mem_closedBall_zero_iff.mp hx
  have incl:Br⊆B:=Metric.closedBall_subset_closedBall hr1
  by_cases h0:x=0
  · subst x; simp
  have hr:0<r:=norm_pos_iff.mpr h0
  have hs:r • B=Br := by
    change r • (closedBall (0:E) 1)=closedBall 0 r
    rw [← band_zero_eq_ball,homothety_natural_band hr le_rfl zero_le_one,mul_zero,mul_one,band_zero_eq_ball]
  have hρ: (ballLaw E).restrict Br=ENNReal.ofReal (r^d) • cond volume Br := by
    change (((volume B)⁻¹ • (volume:Measure E).restrict B).restrict Br)=_
    rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset incl,ProbabilityTheory.cond,smul_smul]
    have hm : volume Br=ENNReal.ofReal (r^d)*volume B := by rw [← hs,Measure.addHaar_smul_of_nonneg volume hr.le]
    rw [hm,ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne') (.inl ENNReal.ofReal_ne_top)]
    rw [← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' ENNReal.ofReal_ne_top,one_mul]
  let g:=r⁻¹ • x
  have hg:‖g‖=1:=norm_smul_inv_norm (𝕜:=ℝ) h0
  have hxg:r • g=x := smul_inv_smul₀ hr.ne' x
  have hp := homothety_uniform r hr B
  have hh:(∫ y:E,dist x y ∂cond volume Br) = r*ballPot e := by
    rw [←hs,← hp.integral_comp (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv.measurableEmbedding
      (fun y:E=>dist x y)]
    change (∫y:E,dist x (r • y) ∂ballLaw E)=_
    rw [←hxg]
    simp only [dist_smul₀,Real.norm_of_nonneg hr.le,integral_const_mul]
    exact congrArg (r*·) (ballPot_radial (E:=E) (a:=g) (b:=e) (hg.trans he.symm))
  change (∫y:E,dist x y ∂(ballLaw E).restrict Br)=_
  rw [hρ,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _),hh,pow_succ]; ring

/-- Homogeneity and radial ordering give the exact relation between the mean on two ball
points and the potential of a point on the boundary, in every dimension. -/
theorem ballMean_eq_boundary (e:E) (he:‖e‖=1) :
    ballMean E= (2*(dimension E:ℝ)/(2*(dimension E:ℝ)+1))*ballPot e := by
  rw [lower_triangle]
  have h:(fun x:E=>∫ y in closedBall (0:E) ‖x‖,dist x y ∂ballLaw E)=ᵐ[ballLaw E]
      (fun x=>‖x‖^(dimension E+1)*ballPot e) :=
    unitBall_support.mono (fun x hx=>shrink_row e he x hx)
  rw [integral_congr_ae h,integral_mul_const,ball_abs_moment]
  simp only [Nat.cast_add,Nat.cast_one]
  ring_nf

end DistanceVariance.Cavity
#print axioms DistanceVariance.Cavity.ballMean_eq_boundary
