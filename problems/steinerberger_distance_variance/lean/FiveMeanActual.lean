module

public import problems.steinerberger_distance_variance.lean.KernelLower
public import problems.steinerberger_distance_variance.lean.AngularProjection
public import problems.steinerberger_distance_variance.lean.AnnulusMoments
public import problems.steinerberger_distance_variance.lean.BallReduction
public import problems.steinerberger_distance_variance.lean.VolumeScaling

@[expose] public section


noncomputable section
namespace DistanceVariance.FiveMeanActual
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def M5 (r s : ℝ) : ℝ :=
  if r≤s then s+2*r^2/(5*s)-r^4/(35*s^3)
  else r+2*s^2/(5*r)-s^4/(35*r^3)

theorem K5 (hd : Module.finrank ℝ E=5) (e:E) (he:‖e‖=1) {r s : ℝ}
    (hr : 0<r) (hs : 0<s) :
    sphericalDistanceKernel (s • e) (r^2) = (volume : Measure E).toSphere.real univ * M5 r s := by
  let C := (volume : Measure E).toSphere.real univ
  have : NeZero ((volume : Measure E).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hC : 0<C := measureReal_univ_pos
  change sphericalDistanceKernel (s • e) (r^2) = C*M5 r s
  rw [mul_comm C]
  apply (div_eq_iff hC.ne').mp
  have H := normalized_kernel_beta 2 hd e he r s hr.le hs.le
  rw [H]
  by_cases h : r ≤ s
  · have H := KernelLower.g5_exact (div_nonneg hr.le hs.le) ((div_le_one hs).mpr h)
    have H' : (fun z : ℝ => Real.sqrt (r^2+s^2-2*r*s*z)) = fun z =>
      s*KernelLower.g (r/s) z := by
      funext z; unfold KernelLower.g
      have h := Real.sqrt_mul (sq_nonneg s) (1+(r/s)^2-2*(r/s)*z)
      rw [Real.sqrt_sq hs.le] at h
      rw [← h]
      congr 1
      field_simp [hs.ne']; ring
    rw [H',integral_const_mul,H,M5,ite_eq_left h]
    field_simp [hs.ne']
  · have H := KernelLower.g5_exact (div_nonneg hs.le hr.le) ((div_le_one hr).mpr (le_of_not_ge h))
    have H' : (fun z : ℝ => Real.sqrt (r^2+s^2-2*r*s*z)) = fun z =>
      r*KernelLower.g (s/r) z := by
      funext z; unfold KernelLower.g
      have h := Real.sqrt_mul (sq_nonneg r) (1+(s/r)^2-2*(s/r)*z)
      rw [Real.sqrt_sq hr.le] at h
      rw [← h]
      congr 1
      field_simp [hr.ne']
    rw [H',integral_const_mul,H,M5,ite_eq_right h]
    field_simp [hr.ne']

/-- Polar integration in the unscaled five-dimensional band for arbitrary
radial integrand. This specializes the Haar formula; no angular law is assumed. -/
theorem radial5 (hd : Module.finrank ℝ E=5) {q : ℝ} (hq : 0<q) (hq1 : q≤1) (f : ℝ → ℝ) :
    (∫ x in band (E:=E) q 1, f ‖x‖) = 5*(volume : Measure E).real (ball 0 1) *
      (∫ s in q..1, s^4*f s) := by
  let g : ℝ → ℝ := (Icc q 1).indicator f
  have h : (band (E:=E) q 1).indicator (fun x => f ‖x‖) = fun x => g ‖x‖ := by
    funext x; by_cases hx : x ∈ band (E:=E) q 1
    · have h' : ‖x‖ ∈ Icc q 1 := hx
      simp [g,indicator_of_mem hx,indicator_of_mem h']
    · have h' : ‖x‖ ∉ Icc q 1 := hx
      simp [g,indicator_of_notMem hx,indicator_of_notMem h']
  rw [← integral_indicator (band_closed q 1).measurableSet,h,integral_fun_norm_addHaar volume g,hd]
  norm_num [nsmul_eq_mul,smul_eq_mul]
  have H : Set.EqOn (fun s : ℝ => s^4*g s) ((Icc q 1).indicator (fun s => s^4*f s)) (Ioi 0) := by
    intro s hs; by_cases h : s ∈ Icc q 1 <;> simp [g,h]
  rw [setIntegral_congr_fun measurableSet_Ioi H,setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (show Icc q 1 ⊆ Ioi 0 from fun x hx => hq.trans_le hx.1),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hq1]
  ring

theorem row_actual5 (hd : Module.finrank ℝ E=5) (e:E) (he:‖e‖=1)
    {q : ℝ} (hq : 0<q) (hq1 : q<1) (x:E) (hx : x∈band q 1) :
    (∫ y in band (E:=E) q 1, dist x y) =
      5*(volume : Measure E).real (ball 0 1)*(∫ s in q..1,s^4*M5 ‖x‖ s) := by
  let μ : Measure E := volume.restrict (band q 1)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact (band_compact q 1).measure_lt_top⟩
  have hr : IsRadial (fun x : E => ∫ y, dist x y ∂μ) := by
    have H : band (E:=E) q 1 = radialBand (q^2) 1 := by
      rw [band_eq_sq q 1 hq.le zero_le_one,show (1:ℝ)^2=1 by norm_num]
      rfl
    change IsRadial (fun x : E => ∫ y in band (E:=E) q 1, dist x y)
    rw [H]
    exact shellPot_radial _ _
  have hi : Integrable (fun y : E => ‖y‖) μ := by
    change IntegrableOn (fun y : E => ‖y‖) (band q 1) volume
    simpa only [pow_one] using band_integrable (volume : Measure E) q 1 1
  let C := (volume : Measure E).toSphere.real univ
  have : NeZero ((volume : Measure E).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hC : 0<C := measureReal_univ_pos
  have H := AngularProjection.radial_potential_average μ id measurable_id hi hr x
  have hEq : ∀ᵐ y ∂μ, sphericalDistanceKernel y (‖x‖^2) = C*M5 ‖x‖ ‖y‖ := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure E)) (band_closed q 1).measurableSet] with y hy
    have H := K5 hd e he (hq.trans_le hx.1) (hq.trans_le hy.1)
    have R : sphericalDistanceKernel y (‖x‖^2) =
        sphericalDistanceKernel (‖y‖ • e) (‖x‖^2) :=
      sphericalKernel_radial _ (by simp [norm_smul,he])
    exact R.trans H
  simp only [id_eq] at H
  rw [integral_congr_ae hEq,integral_const_mul] at H
  have H' := mul_left_cancel₀ hC.ne' H
  change (∫ y in band (E:=E) q 1, dist x y) = (∫ y in band (E:=E) q 1, M5 ‖x‖ ‖y‖) at H'
  rw [H',radial5 hd hq hq1.le (M5 ‖x‖)]

/-- Integral of the scalar angular kernel over a five-dimensional radial row. -/
def Row5 (q r : ℝ) : ℝ :=
  r*(r^5-q^5)/5 + 2*(r^7-q^7)/(35*r) - (r^9-q^9)/(315*r^3) +
  (1-r^6)/6 + r^2*(1-r^4)/10 - r^4*(1-r^2)/70

theorem row5_exact {q r : ℝ} (hq : 0<q) (hqr : q≤r) (hr1 : r≤1) :
    (∫ s in q..1, s^4*M5 r s) = Row5 q r := by
  have hr : 0<r := hq.trans_le hqr
  let L : ℝ → ℝ := fun s => r*s^4+(2/(5*r))*s^6-(1/(35*r^3))*s^8
  let U : ℝ → ℝ := fun s => s^5+(2*r^2/5)*s^3-(r^4/35)*s
  have hL : EqOn (fun s => s^4*M5 r s) L (uIcc q r) := by
    intro s hs; rw [uIcc_of_le hqr] at hs
    by_cases h : r≤s
    · have h' : s=r := le_antisymm hs.2 h
      subst s; dsimp [L]; rw [M5,ite_eq_left le_rfl]
      field_simp [hr.ne']
    · dsimp [L]; rw [M5,ite_eq_right h]; field_simp [hr.ne']
  have hU : EqOn (fun s => s^4*M5 r s) U (uIcc r 1) := by
    intro s hs; rw [uIcc_of_le hr1] at hs
    have hp : 0<s := hr.trans_le hs.1
    dsimp [U]; rw [M5,ite_eq_left hs.1]; field_simp [hp.ne']
  have iL : IntervalIntegrable L volume q r := (show Continuous L by dsimp [L]; fun_prop).intervalIntegrable _ _
  have iU : IntervalIntegrable U volume r 1 := (show Continuous U by dsimp [U]; fun_prop).intervalIntegrable _ _
  have iL' : IntervalIntegrable (fun s => s^4*M5 r s) volume q r := iL.congr (hL.symm.mono uIoc_subset_uIcc)
  have iU' : IntervalIntegrable (fun s => s^4*M5 r s) volume r 1 := iU.congr (hU.symm.mono uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals iL' iU',
    intervalIntegral.integral_congr hL,intervalIntegral.integral_congr hU]
  have hL' : (∫ s in q..r, L s) = r*(r^5-q^5)/5+2*(r^7-q^7)/(35*r)-(r^9-q^9)/(315*r^3) := by
    dsimp [L]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    norm_num [integral_pow]; ring
  have hU' : (∫ s in r..1, U s) = (1-r^6)/6+r^2*(1-r^4)/10-r^4*(1-r^2)/70 := by
    dsimp [U]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    norm_num [integral_pow,integral_id]; ring
  rw [hL',hU']; unfold Row5; ring

/-- Polynomial numerator of the normalized distance mean, computed by the
radial double integral and kept in its sparse symbolic form. -/
def N5 (q : ℝ) : ℝ :=
  10*((1-q^11)/11-q^5*(1-q^6)/6) +
  (20/7)*((1-q^11)/11-q^7*(1-q^4)/4) -
  (10/63)*((1-q^11)/11-q^9*(1-q^2)/2)

theorem radial_mean_integral {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    25*(∫ r in q..1, r^4*Row5 q r) = N5 q := by
  let F : ℝ → ℝ := fun r =>
    (1/5:ℝ)*(r^10-q^5*r^5)+(2/35)*(r^10-q^7*r^3)-(1/315)*(r^10-q^9*r) +
    (r^4-r^10)/6+(r^6-r^10)/10-(r^8-r^10)/70
  have H : EqOn (fun r => r^4*Row5 q r) F (uIcc q 1) := by
    intro r hr
    rw [uIcc_of_le hq1.le] at hr
    have hrp : 0<r := hq.trans_le hr.1
    dsimp [Row5,F]
    field_simp [hrp.ne']
  rw [intervalIntegral.integral_congr H]
  -- Use an explicit polynomial antiderivative.
  let A : ℝ → ℝ := fun r =>
    (1/5:ℝ)*(r^11/11-q^5*r^6/6)+(2/35)*(r^11/11-q^7*r^4/4)-
    (1/315)*(r^11/11-q^9*r^2/2)+
    (r^5/5-r^11/11)/6+(r^7/7-r^11/11)/10-(r^9/9-r^11/11)/70
  have Hd (r : ℝ) : HasDerivAt A (F r) r := by
    have h5 := (hasDerivAt_pow 5 r).div_const 5
    have h6 := (hasDerivAt_pow 6 r).div_const 6
    have h7 := (hasDerivAt_pow 7 r).div_const 7
    have h9 := (hasDerivAt_pow 9 r).div_const 9
    have h11 := (hasDerivAt_pow 11 r).div_const 11
    have h4 := (hasDerivAt_pow 4 r).div_const 4
    have h2 := (hasDerivAt_pow 2 r).div_const 2
    have D := (((((h11.sub (h6.const_mul (q^5))).const_mul (1/5:ℝ)).add
      ((h11.sub (h4.const_mul (q^7))).const_mul (2/35:ℝ))).sub
      ((h11.sub (h2.const_mul (q^9))).const_mul (1/315:ℝ))).add
      ((h5.sub h11).div_const 6)).add ((h7.sub h11).div_const 10) |>.sub ((h9.sub h11).div_const 70)
    convert D using 1
    · funext x; dsimp [A]; ring
    · dsimp [F]; norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => Hd r)
    (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) ..)]
  unfold N5 A
  ring

open ProbabilityTheory BallReduction

/-- Raw two-point integral of a five-dimensional annulus has exactly the
polynomial N5, times the square of the unit ball volume. -/
theorem raw_five_mean (hd : Module.finrank ℝ E=5) {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    (∫ x in band (E:=E) q 1, ∫ y in band (E:=E) q 1, dist x y) =
      (volume : Measure E).real (ball 0 1)^2 * N5 q := by
  obtain ⟨x,hx⟩:=exists_ne (0:E)
  let e:=‖x‖⁻¹ • x
  have he : ‖e‖=1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  let V := (volume : Measure E).real (ball 0 1)
  have heq : EqOn (fun x:E => ∫ y in band (E:=E) q 1, dist x y)
      (fun x => 5*V*Row5 q ‖x‖) (band q 1) := by
    intro x hx
    change (∫ y in band (E:=E) q 1, dist x y) = 5*V*Row5 q ‖x‖
    rw [row_actual5 hd e he hq hq1 x hx,row5_exact hq hx.1 hx.2]
  rw [setIntegral_congr_fun (band_closed q 1).measurableSet heq,integral_const_mul,
    radial5 hd hq hq1.le (Row5 q)]
  have H := radial_mean_integral hq hq1
  change 5*V*(5*V*(∫ r in q..1,r^4*Row5 q r)) = V^2*N5 q
  rw [← H]
  ring

theorem actual_five_mean (hd : Module.finrank ℝ E=5) {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    avgD (cond (volume : Measure E) (band q 1)) (cond volume (band q 1)) =
      N5 q / (1-q^5)^2 := by
  let V := (volume : Measure E).real (ball 0 1)
  let C := (volume : Measure E).real (band q 1)
  have hV : 0<V := unitvol_pos volume
  have hC : C=V*(1-q^5) := by simpa [C,V,unitvol,dimension,hd] using band_mass (volume : Measure E) q 1 hq.le hq1.le
  have hq5 : 0<1-q^5 := sub_pos.mpr (by simpa using pow_lt_pow_left₀ hq1 hq.le (by norm_num : (5:ℕ)≠0))
  unfold avgD ProbabilityTheory.cond
  simp_rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  rw [integral_const_mul]
  change C⁻¹*(C⁻¹*(∫ x in band (E:=E) q 1, ∫ y in band (E:=E) q 1,dist x y)) = _
  rw [raw_five_mean hd hq hq1,hC]
  change (V*(1-q^5))⁻¹*((V*(1-q^5))⁻¹*(V^2*N5 q)) = _
  field_simp [hV.ne',hq5.ne']

theorem actual_five_variance (hd : Module.finrank ℝ E=5) {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    normalizedDistanceVariance (band (E:=E) q 1) =
      (10/7)*(1-q^7)/(1-q^5)-(N5 q/(1-q^5)^2)^2 := by
  let B : Set E := band q 1
  let μ : Measure E := cond volume B
  let V := (volume : Measure E).real (ball 0 1)
  let C := (volume : Measure E).real B
  have hV : 0<V := unitvol_pos volume
  have hC : C=V*(1-q^5) := by simpa [B,C,V,unitvol,dimension,hd] using band_mass (volume : Measure E) q 1 hq.le hq1.le
  have hq5 : 0<1-q^5 := sub_pos.mpr (by simpa using pow_lt_pow_left₀ hq1 hq.le (by norm_num : (5:ℕ)≠0))
  have hCpos : 0<C := hC ▸ mul_pos hV hq5
  have hB : volume B ≠ 0 := by
    intro h
    have K : C=0 := by simp [C,Measure.real,h]
    linarith
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hB (band_compact q 1).measure_ne_top
  have h2 : Integrable (fun x:E => ‖x‖^2) μ :=
    (band_integrable (volume : Measure E) q 1 2).smul_measure (ENNReal.inv_ne_top.mpr hB)
  have hc : ∫ x:E,x ∂μ = 0 := by
    have H : B = radialBand (q^2) 1 := by
      unfold B; rw [band_eq_sq q 1 hq.le zero_le_one,show (1:ℝ)^2=1 by norm_num]; rfl
    simp [μ,ProbabilityTheory.cond,H,integral_smul_measure,band_center]
  have hM : (∫ x:E,‖x‖^2 ∂μ)=(5/7)*(1-q^7)/(1-q^5) := by
    change (∫ x:E,‖x‖^2 ∂cond volume B) = _
    rw [ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
    change C⁻¹*(∫ x in band (E:=E) q 1,‖x‖^2) = _
    rw [band_second volume q 1 hq.le hq1.le]
    simp only [dimension,hd,Nat.cast_ofNat,Nat.reduceAdd,one_pow]
    norm_num only [show (5:ℝ)+2=7 by norm_num]
    change C⁻¹ * (V*(5/7)*(1-q^7)) = _
    rw [hC]
    field_simp [hV.ne',hq5.ne']
  have HV := centered_pair_variance μ h2 hc
  change normalizedDistanceVariance B = 2*(∫ x:E, ‖x‖^2 ∂μ) - (avgD μ μ)^2 at HV
  rw [hM,show avgD μ μ = N5 q / (1-q^5)^2 from actual_five_mean hd hq hq1] at HV
  rw [HV]
  ring

#print axioms actual_five_mean
#print axioms actual_five_variance
#print axioms K5
#print axioms row_actual5
#print axioms row5_exact
#print axioms radial_mean_integral

end DistanceVariance.FiveMeanActual
