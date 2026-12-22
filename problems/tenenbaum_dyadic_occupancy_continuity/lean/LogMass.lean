module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.MertensTail

@[expose] public section
namespace Occupancy
open MeasureTheory Set intervalIntegral Finset
open scoped BigOperators
noncomputable section

/-- Linear Abel summation gives the weighted prime-log estimate directly
from the same quantitative reciprocal estimate. -/
theorem weighted_log_mass (H:ℕ) (hH:2≤H) (hM:MertensRecipQuant) :
    ∃ M:ℝ,0≤M ∧ ∀ t≥Real.log (H:ℝ),
      (∑ i:↑(tailPrimes H t), (Real.log i.val)/(i.val:ℝ))≤M*t := by
  obtain ⟨C,K,hK0,hK⟩:=hM
  let z:=Real.log (H:ℝ)
  have hz:0<z := Real.log_pos (by exact_mod_cast (show 1<H by omega))
  let M:=1+3*K/z^2
  refine ⟨M,by positivity,?_⟩
  intro t hzt
  have ht:=hz.trans_le hzt
  let q : ↑(tailPrimes H t)→ℝ := fun i=>1/(i.val:ℝ)
  let ell : ↑(tailPrimes H t)→ℝ := fun i=>Real.log i.val
  let A:=recipTail q ell
  let m : ℝ→ℝ := fun s=>Real.log t-Real.log s
  let R : ℝ→ℝ := fun s=>A s-m s
  have hApprox (s:ℝ) (hs:s∈Icc z t) :
      |R s|≤K/t^2+K/s^2 := prime_tail_error H hH hK hs.1 hs.2
  have hAb := abel_tail q ell z t hzt (fun i=>(mem_tailPrimes.mp i.property).2.2)
    (fun s:ℝ=>s) (fun _=>1)
    (fun x _=>hasDerivAt_id x) continuous_const
  have hfilter : Finset.univ.filter (fun i : ↑(tailPrimes H t)=>z<ell i)=Finset.univ := by
    ext i
    simp only [mem_filter,Finset.mem_univ,true_and]
    have hi := (mem_tailPrimes.mp i.property)
    have hHr : (0:ℝ) < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
    have hir : (0:ℝ) < (i.val:ℝ) := by exact_mod_cast hi.1.pos
    have Hlt : (H:ℝ) < (i.val:ℝ) := by exact_mod_cast hi.2.1
    exact iff_true_intro ((Real.log_lt_log_iff hHr hir).mpr Hlt)
  rw [hfilter] at hAb
  simp only [mul_one] at hAb
  have hmain : (∑ i:↑(tailPrimes H t),Real.log i.val/(i.val:ℝ)) =
      A z*z+∫ s in z..t,A s := by
    rw [←hAb]
    apply sum_congr rfl
    intro i _
    dsimp [q,ell]
    ring
  have hmc : ContinuousOn m (uIcc z t) := by
    unfold m
    apply continuousOn_const.sub
    rw [uIcc_of_le hzt]
    exact Real.continuousOn_log.mono (fun x hx=>by
      simp only [mem_compl_iff,mem_singleton_iff]
      exact (hz.trans_le hx.1).ne')
  have hAi : IntervalIntegrable A volume z t := recipTail_integrable q ell hzt
  have hRi : IntervalIntegrable R volume z t := hAi.sub hmc.intervalIntegrable
  have hmInt : (∫ s in z..t,m s)=t-(z*m z+z) := by
    let V : ℝ→ℝ := fun x=>x*m x+x
    have H : (∫ s in z..t,m s)=V t-V z := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=V)
      · rw [uIcc_of_le hzt]
        intro x hx
        have hx0:=hz.trans_le hx.1
        have hd := (hasDerivAt_id x).mul ((Real.hasDerivAt_log hx0.ne').const_sub (Real.log t))
        have hd' := hd.add (hasDerivAt_id x)
        convert hd' using 1
        · rfl
        · dsimp [m,id]
          field_simp
          ring
      · exact hmc.intervalIntegrable
    rw [H]
    dsimp [V,m]
    ring
  have hsplit : (∫ s in z..t,A s)=(∫ s in z..t,m s)+(∫ s in z..t,R s) := by
    rw [←intervalIntegral.integral_add hmc.intervalIntegrable hRi]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [R]
    ring
  have hrz : R z*z≤2*K/z := by
    have H := hApprox z ⟨le_rfl,hzt⟩
    have H2 : K/t^2≤K/z^2 := div_le_div_of_nonneg_left hK0 (by positivity)
      (pow_le_pow_left₀ hz.le hzt _)
    have H3 : R z≤2*K/z^2 := by rw [mul_div_assoc]; linarith [le_abs_self (R z)]
    calc
      _ ≤ (2*K/z^2)*z := mul_le_mul_of_nonneg_right H3 hz.le
      _ = _ := by field_simp
  have hRiBound : (∫ s in z..t,R s)≤K/z := by
    have hC : ContinuousOn (fun s:ℝ=>K/t^2+K/s^2) (uIcc z t) := by
      rw [uIcc_of_le hzt]
      have hInv := inv_continuousOn_icc (t:=t) hz
      have H := hInv.pow 2
      change ContinuousOn (fun s:ℝ=>(1/s)^2) (Icc z t) at H
      have H2 : ContinuousOn (fun s:ℝ=>1/s^2) (Icc z t) := by simpa [one_div,inv_pow] using H
      have H3 : ContinuousOn (fun s:ℝ=>K/s^2) (Icc z t) := by
        simpa [div_eq_mul_inv] using H2.const_mul K
      exact continuousOn_const.add H3
    have HB := intervalIntegral.integral_mono_on hzt hRi hC.intervalIntegrable (fun x hx=>
      (le_abs_self _).trans (hApprox x hx))
    apply HB.trans
    have hKinv : IntervalIntegrable (fun x:ℝ=>K*(1/x^2)) volume z t := by
      have hu:=inv_continuousOn_icc (t:=t) hz
      have HH := hu.pow 2
      change ContinuousOn (fun s:ℝ=>(1/s)^2) (Icc z t) at HH
      have H2 : ContinuousOn (fun s:ℝ=>1/s^2) (Icc z t) := by simpa [one_div,inv_pow] using HH
      rw [←uIcc_of_le hzt] at H2
      exact (H2.const_mul K).intervalIntegrable
    have hfun : (fun s:ℝ=>K/t^2+K/s^2) = fun s=>K/t^2+K*(1/s^2) := by funext x; ring
    rw [hfun,intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hKinv,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,invsq_integral hz hzt]
    simp only [smul_eq_mul]
    have hsmall : (t-z)*(K/t^2)≤K/t := calc
      _ ≤ t*(K/t^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
    have he : K*(1/z-1/t)=K/z-K/t := by ring
    rw [he]
    linarith
  rw [hmain,hsplit,hmInt]
  have hAz:A z=m z+R z := by dsimp [R]; ring
  rw [hAz]
  have hBound : (m z+R z)*z+(t-(z*m z+z))+(∫ s in z..t,R s)≤t+3*K/z := by
    have H : 0≤z := hz.le
    rw [add_mul]
    simp only [mul_div_assoc] at hrz ⊢
    linarith [mul_comm (m z) z]
  rw [←add_assoc]
  apply hBound.trans
  unfold M
  have hzt' : z ≤ t := hzt
  have H := mul_le_mul_of_nonneg_left hzt' (by positivity : 0≤3*K/z^2)
  calc
    _ = t+(3*K/z^2)*z := by field_simp
    _ ≤ t+(3*K/z^2)*t := add_le_add le_rfl H
    _ = _ := by ring

#print axioms weighted_log_mass
end
end Occupancy

