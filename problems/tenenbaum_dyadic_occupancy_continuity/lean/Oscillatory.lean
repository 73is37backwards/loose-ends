module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Abel

@[expose] public section
namespace Occupancy
open MeasureTheory Set intervalIntegral Finset
open scoped BigOperators
noncomputable section

theorem log_tail_ibp {z t θ : ℝ} (hz:0<z) (hzt:z≤t) :
    (Real.log t-Real.log z)*Real.cos (θ*z)+
      (∫ s in z..t,(Real.log t-Real.log s)*(-Real.sin (θ*s)*θ)) =
      ∫ s in z..t,Real.cos (θ*s)/s := by
  have ht:=hz.trans_le hzt
  have hlog : ContinuousOn Real.log (uIcc z t) := by
    rw [uIcc_of_le hzt]
    apply Real.continuousOn_log.mono
    intro x hx
    simpa only [mem_compl_iff,mem_singleton_iff] using (hz.trans_le hx.1).ne'
  have hu : ContinuousOn (fun s : ℝ=>Real.log t-Real.log s) (uIcc z t) :=
    continuousOn_const.sub hlog
  have hu' : ContinuousOn (fun s:ℝ=> -(1/s)) (uIcc z t) := by
    rw [uIcc_of_le hzt]
    exact (inv_continuousOn_icc hz).neg
  have hv : Continuous (fun s:ℝ=>Real.cos (θ*s)) := by fun_prop
  have hv' : Continuous (fun s:ℝ=> -Real.sin (θ*s)*θ) := by fun_prop
  have hdu (x:ℝ) (hx:x∈Ioo (min z t) (max z t)) :
      HasDerivAt (fun s:ℝ=>Real.log t-Real.log s) (-(1/x)) x := by
    rw [min_eq_left hzt,max_eq_right hzt] at hx
    have H := (Real.hasDerivAt_log (hz.trans hx.1).ne').const_sub (Real.log t)
    simpa [one_div] using H
  have hdv (x:ℝ) :
      HasDerivAt (fun s:ℝ=>Real.cos (θ*s)) (-Real.sin (θ*x)*θ) x := by
    have H := (Real.hasDerivAt_cos (θ*x)).comp x ((hasDerivAt_id x).const_mul θ)
    simp only [mul_one] at H
    change HasDerivAt (fun s:ℝ=>Real.cos (θ*s)) (-Real.sin (θ*x)*θ) x at H
    exact H
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu
    hv.continuousOn hdu (fun x _=>hdv x) hu'.intervalIntegrable (hv'.intervalIntegrable _ _)
  have hneg : (∫ s in z..t, -(1/s)*Real.cos (θ*s)) =
      -(∫ s in z..t,Real.cos (θ*s)/s) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hneg,sub_self,zero_mul,zero_sub] at H
  linarith

theorem oscillatory_tail_bound {ι : Type*} [Fintype ι] (q ell : ι→ℝ)
    (z t θ K : ℝ) (hz:0<z) (hzt:z≤t) (hθ:0<θ) (hcut:1≤θ*z) (hK:0≤K)
    (ht:∀ i,ell i≤t)
    (hApprox : ∀ s∈Icc z t,|recipTail q ell s-(Real.log t-Real.log s)|≤K/t^2+K/s^2) :
    |∑ i∈univ.filter (fun i=>z<ell i),q i*Real.cos (θ*ell i)|≤
      2+2*K/z^2+θ*K/z := by
  have ht0:=hz.trans_le hzt
  let g : ℝ→ℝ := fun s=>Real.cos (θ*s)
  let g' : ℝ→ℝ := fun s=> -Real.sin (θ*s)*θ
  let A:=recipTail q ell
  let m : ℝ→ℝ := fun s=>Real.log t-Real.log s
  let R : ℝ→ℝ := fun s=>A s-m s
  let J := ∫ s in z..t,Real.cos (θ*s)/s
  have hgc : Continuous g' := by dsimp [g'];fun_prop
  have hgd (x:ℝ) (_hx:x∈Icc z t) : HasDerivAt g (g' x) x := by
    dsimp [g,g']
    have H := (Real.hasDerivAt_cos (θ*x)).comp x ((hasDerivAt_id x).const_mul θ)
    simp only [mul_one] at H
    change HasDerivAt (fun s:ℝ=>Real.cos (θ*s)) (-Real.sin (θ*x)*θ) x at H
    exact H
  have hAb:=abel_tail q ell z t hzt ht g g' hgd hgc
  have hm := log_tail_ibp (θ:=θ) hz hzt
  have hmc : ContinuousOn m (uIcc z t) := by
    unfold m
    apply continuousOn_const.sub
    rw [uIcc_of_le hzt]
    exact Real.continuousOn_log.mono (fun x hx=>by
      simp only [mem_compl_iff,mem_singleton_iff]
      exact (hz.trans_le hx.1).ne')
  have hAi : IntervalIntegrable A volume z t := recipTail_integrable q ell hzt
  have hRi : IntervalIntegrable R volume z t := hAi.sub hmc.intervalIntegrable
  have hRprod : IntervalIntegrable (fun s=>R s*g' s) volume z t :=
    hRi.mul_continuousOn hgc.continuousOn
  have hInt : (∫ s in z..t,A s*g' s) =
      (∫ s in z..t,m s*g' s)+(∫ s in z..t,R s*g' s) := by
    rw [←intervalIntegral.integral_add
      (hmc.intervalIntegrable.mul_continuousOn hgc.continuousOn) hRprod]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [R]
    ring
  have hEq : (∑ i∈univ.filter (fun i=>z<ell i),q i*Real.cos (θ*ell i)) =
      J+R z*g z+∫ s in z..t,R s*g' s := by
    change (∑ i∈univ.filter (fun i=>z<ell i),q i*g (ell i))=_
    rw [hAb,hInt]
    change m z*g z+(∫ s in z..t,m s*g' s)=J at hm
    rw [←hm]
    dsimp [R,A]
    ring
  have hB : |R z*g z|≤2*K/z^2 := by
    have H := hApprox z ⟨le_rfl,hzt⟩
    change |R z|≤_ at H
    rw [abs_mul]
    have hG : |g z|≤1 := Real.abs_cos_le_one _
    have H1 := (mul_le_mul_of_nonneg_left hG (abs_nonneg (R z))).trans_eq (mul_one _)
    have H2 : K/t^2≤K/z^2 := by
      exact div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ hz.le hzt _)
    calc
      _ ≤ |R z| := H1
      _ ≤ K/t^2+K/z^2 := H
      _ ≤ _ := by rw [mul_div_assoc]; linarith
  have hIntBound : |∫ s in z..t,R s*g' s|≤θ*K/z := by
    have hI : ContinuousOn (fun s:ℝ=>θ*(K/t^2+K/s^2)) (uIcc z t) := by
      rw [uIcc_of_le hzt]
      have hInv := inv_continuousOn_icc (t:=t) hz
      have H := hInv.pow 2
      change ContinuousOn (fun s:ℝ=>(1/s)^2) (Icc z t) at H
      have H2 : ContinuousOn (fun s:ℝ=>1/s^2) (Icc z t) := by simpa [one_div,inv_pow] using H
      have H3 : ContinuousOn (fun s:ℝ=>K/s^2) (Icc z t) := by
        simpa [div_eq_mul_inv] using H2.const_mul K
      exact (continuousOn_const.add H3).const_mul θ
    have H := intervalIntegral.integral_mono_on hzt hRprod.abs hI.intervalIntegrable (fun x hx=>by
      have ha := hApprox x hx
      change |R x|≤_ at ha
      have hG : |g' x|≤θ := by
        dsimp [g']; rw [abs_mul,abs_neg,abs_of_nonneg hθ.le]
        simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (θ*x)) hθ.le
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hG (abs_nonneg _)).trans
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_right ha hθ.le))
    apply (intervalIntegral.abs_integral_le_integral_abs hzt).trans (H.trans _)
    have hKinv : IntervalIntegrable (fun x:ℝ=>K*(1/x^2)) volume z t := by
      have hu:=inv_continuousOn_icc (t:=t) hz
      have HH := hu.pow 2
      change ContinuousOn (fun s:ℝ=>(1/s)^2) (Icc z t) at HH
      have H2 : ContinuousOn (fun s:ℝ=>1/s^2) (Icc z t) := by simpa [one_div,inv_pow] using HH
      rw [←uIcc_of_le hzt] at H2
      exact (H2.const_mul K).intervalIntegrable
    have hsplit : (∫ s in z..t,θ*(K/t^2+K/s^2)) =
        θ*((t-z)*(K/t^2)+K*(1/z-1/t)) := by
      rw [intervalIntegral.integral_const_mul]
      have hfun : (fun s:ℝ=>K/t^2+K/s^2) = fun s=>K/t^2+K*(1/s^2) := by
        funext x; ring
      rw [hfun,intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hKinv,
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul,invsq_integral hz hzt]
      simp [smul_eq_mul]
    rw [hsplit]
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hθ.le
    have hsmall : (t-z)*(K/t^2)≤K/t := calc
      _ ≤ t*(K/t^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = K/t := by field_simp
    have he : K*(1/z-1/t)=K/z-K/t := by ring
    rw [he]
    linarith
  rw [hEq]
  let X:=R z*g z
  let Y:=∫ s in z..t,R s*g' s
  change |J+X+Y|≤_
  have hJ : |J|≤2 := cosine_integral_bound hz hzt hθ hcut
  have hX : |X|≤2*K/z^2 := hB
  have hY : |Y|≤θ*K/z := hIntBound
  exact (abs_add_le (J+X) Y).trans
    ((add_le_add (abs_add_le J X) (le_refl _)).trans (add_le_add (add_le_add hJ hX) hY))

#print axioms oscillatory_tail_bound
end
end Occupancy

