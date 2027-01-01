module
public import problems.kucheriaviy_log_density.lean.PrimeEstimates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset

def shellErrorBound (t K : ℕ) : ℝ :=
  3*(6*(K:ℝ)/t + 1/((t:ℝ)*Real.log 2)^2 +
    2*(Real.log (4*(t:ℝ)^3)+1/((t:ℝ)*Real.log 2)^2)/K)

theorem dyad_log_bounds {N : ℕ} (hN : 0 < N) :
    (dyad N:ℝ)*Real.log 2 ≤ Real.log N ∧ Real.log N < ((dyad N:ℝ)+1)*Real.log 2 := by
  have hlo : (2:ℕ)^dyad N≤N := Nat.pow_log_le_self _ hN.ne'
  have hhi : N<(2:ℕ)^(dyad N+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl := Real.log_le_log (show 0<(2:ℝ)^dyad N by positivity) (show (2:ℝ)^dyad N≤(N:ℝ) by exact_mod_cast hlo)
  have hh := Real.log_lt_log (show 0<(N:ℝ) by exact_mod_cast hN) (show (N:ℝ)<(2:ℝ)^(dyad N+1) by exact_mod_cast hhi)
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_one] at hl hh
  exact ⟨hl,hh⟩

/-- Dyadic cutoffs replace real-power floors by exact integer division. -/
theorem dyadic_roughShell_bound (rs : RosserSchoenfeldBounds) {z : ℝ} (hz : 0≤z)
    (hz' : z≤5/2) (N t K j : ℕ) (ht : 10≤t) (hL : t^4≤dyad N)
    (hK : 0<K) (hKt : K≤t) (hj : j≤2*(dyad N/t)) :
    roughMassCutoff z (2^(dyad N/t^3)) N - roughMassCutoff z (2^(dyad N/t^3)) (N/2^j) ≤
      shellErrorBound t K * roughMassCutoff z (2^(dyad N/t^3)) N := by
  let L : ℕ := dyad N
  let y : ℕ := L/t^3
  let Y : ℕ := 2^y
  let M : ℕ := N/2^j
  have ht0 : 0<t := by omega
  have ht0' : 0<(t:ℝ) := by exact_mod_cast ht0
  have hK0 : 0<(K:ℝ) := by exact_mod_cast hK
  have hKt' : (K:ℝ)≤t := by exact_mod_cast hKt
  have hL0 : 0<L := by
    exact (pow_pos ht0 4).trans_le hL
  have hL' : (t:ℝ)^4≤(L:ℝ) := by exact_mod_cast hL
  have hLt : t≤L := by
    have h := le_self_pow₀ (by omega : 1≤t) (by decide : 4≠0)
    exact h.trans hL
  have hL0' : 0<(L:ℝ) := by exact_mod_cast hL0
  have hLt' : (t:ℝ)≤L := by exact_mod_cast hLt
  have hN0 : 0<N := by
    by_contra! h
    have he : N=0 := by omega
    simp [he,dyad,Nat.log_zero_right,L] at hL0
  have ht3 : 0<t^3 := by positivity
  have hy : t≤y := (Nat.le_div_iff_mul_le ht3).mpr (by simpa [pow_succ',mul_comm] using hL)
  have hy0 : 0<y := ht0.trans_le hy
  have hy0' : 0<(y:ℝ) := by exact_mod_cast hy0
  have hyL : y≤L := Nat.div_le_self _ _
  have hYN : Y≤N := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hyL).trans (Nat.pow_log_le_self _ hN0.ne')
  have hY : 319≤Y := (show 319≤(2:ℕ)^10 by decide).trans (Nat.pow_le_pow_right (by decide) (ht.trans hy))
  have hjt : j*t≤2*L := calc
    _≤(2*(L/t))*t := Nat.mul_le_mul_right _ hj
    _=2*((L/t)*t) := by ring
    _≤_ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hjt' : (j:ℝ)*t ≤ 2*L := by exact_mod_cast hjt
  have hj2 : 2*j≤L := by
    have hh : 4*j≤j*t := by
      rw [mul_comm 4 j]
      exact Nat.mul_le_mul_left j (show 4≤t by omega)
    omega
  have hjL : j+1≤L := by omega
  have hM2 : 2≤M := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0<(2:ℕ)) j)).mpr
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right (by decide) hjL).trans (Nat.pow_log_le_self _ hN0.ne')
  have hM : 1<M := by omega
  have hMN : M≤N := Nat.div_le_self _ _
  have hdyM : dyad M=L-j := dyad_div N j
  have hLsub : (↑(L-j):ℝ)=(L:ℝ)-j := Nat.cast_sub (show j≤L by omega)
  have hdelta : Real.log N - Real.log M ≤ ((j:ℝ)+1)*Real.log 2 := by
    have hl := (dyad_log_bounds hN0).2.le
    have hm := (dyad_log_bounds (show 0<M by omega)).1
    change Real.log N≤((L:ℝ)+1)*Real.log 2 at hl
    rw [hdyM,hLsub] at hm
    linarith
  have hv : (L:ℝ)*Real.log 2/(2*K) ≤ Real.log M/K := by
    have hm := (dyad_log_bounds (show 0<M by omega)).1
    rw [hdyM,hLsub] at hm
    have hj2' : 2*(j:ℝ)≤L := by exact_mod_cast hj2
    have hd := Real.log_pos (by norm_num : (1:ℝ)<2)
    apply (le_div_iff₀ hK0).mpr
    have he : ((L:ℝ)*Real.log 2/(2*K))*K = ((L:ℝ)/2)*Real.log 2 := by field_simp [hK0.ne']
    rw [he]
    exact (mul_le_mul_of_nonneg_right (by linarith : (L:ℝ)/2≤(L:ℝ)-j) hd.le).trans hm
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hvt : (t:ℝ)*Real.log 2 ≤ Real.log M/K := by
    refine le_trans ?_ hv
    apply (le_div_iff₀ (by positivity : 0<2*(K:ℝ))).mpr
    have ht10' : (10:ℝ)≤t := by exact_mod_cast ht
    have ht2 : 2*(t:ℝ)*K≤L := by nlinarith [mul_nonneg (show 0≤(t:ℝ) by positivity) (sub_nonneg.mpr hKt'), sq_nonneg ((t:ℝ)^2-1), mul_nonneg (show 0≤(t:ℝ)^2-2 by nlinarith) (sq_nonneg (t:ℝ))]
    nlinarith [mul_nonneg hlog2.le (sub_nonneg.mpr ht2)]
  have hlog319 : Real.log 319 ≤ Real.log M/K := by
    have hlog10 := Real.log_le_log (by norm_num : (0:ℝ)<319) (show (319:ℝ)≤2^10 by norm_num)
    rw [Real.log_pow] at hlog10
    have ht' : (10:ℝ)≤t := by exact_mod_cast ht
    have hh : Real.log 319 ≤ (10:ℝ)*Real.log 2 := by norm_num at hlog10 ⊢; exact hlog10
    exact hh.trans ((mul_le_mul_of_nonneg_right ht' hlog2.le).trans hvt)
  have hv0 : 0<Real.log (M:ℝ)/K := lt_of_lt_of_le (mul_pos ht0' hlog2) hvt
  have hposnum : 0≤((j:ℝ)+1)*Real.log 2 := by positivity
  have hj1 : ((j:ℝ)+1)*t≤3*L := by nlinarith only [hjt',hLt']
  have hterm : (Real.log N-Real.log M)/(Real.log M/K) ≤ 6*(K:ℝ)/t := by
    calc
      _ ≤ (((j:ℝ)+1)*Real.log 2)/((L:ℝ)*Real.log 2/(2*K)) :=
        (div_le_div_of_nonneg_right hdelta hv0.le).trans (div_le_div_of_nonneg_left hposnum (by positivity) hv)
      _ = 2*(K:ℝ)*((j:ℝ)+1)/L := by field_simp [hlog2.ne',hL0'.ne',hK0.ne']
      _ ≤ _ := (div_le_div_iff₀ hL0' ht0').mpr (by nlinarith only [mul_nonneg hK0.le (sub_nonneg.mpr hj1)])
  have hterm2 : 1/(Real.log (M:ℝ)/K)^2 ≤ 1/((t:ℝ)*Real.log 2)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hvt 2)
  have hlogY : Real.log (Y:ℝ)=(y:ℝ)*Real.log 2 := by dsimp [Y]; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hlogY0 : 0<Real.log (Y:ℝ) := by rw [hlogY]; positivity
  have hlogN0 : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hy' : (t:ℝ)≤y := by exact_mod_cast hy
  have hterm3 : 1/(Real.log (Y:ℝ))^2 ≤ 1/((t:ℝ)*Real.log 2)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [hlogY]
    exact mul_le_mul_of_nonneg_right hy' hlog2.le
  have hdivfloor : (L:ℝ)+1≤ 4*(t:ℝ)^3*y := by
    have hrem := Nat.mod_lt L ht3
    have hmod := Nat.mod_add_div L (t^3)
    have he : (L:ℝ) = ((L%(t^3):ℕ):ℝ) + (t:ℝ)^3*y := by exact_mod_cast hmod.symm
    have hr : ((L%(t^3):ℕ):ℝ)+1≤(t:ℝ)^3 := by exact_mod_cast (Nat.succ_le_of_lt hrem)
    have hy1 : (1:ℝ)≤y := by exact_mod_cast (show 1≤y by omega)
    nlinarith only [he,hr,mul_nonneg (show 0≤(t:ℝ)^3 by positivity) (sub_nonneg.mpr hy1),mul_nonneg (show 0≤(t:ℝ)^3 by positivity) hy0'.le]
  have hterm4 : Real.log (Real.log N)-Real.log (Real.log Y) ≤ Real.log (4*(t:ℝ)^3) := by
    rw [←Real.log_div hlogN0.ne' hlogY0.ne']
    apply Real.log_le_log (div_pos hlogN0 hlogY0)
    calc
      _ ≤ (((L:ℝ)+1)*Real.log 2)/Real.log Y := div_le_div_of_nonneg_right (dyad_log_bounds hN0).2.le hlogY0.le
      _ = ((L:ℝ)+1)/y := by rw [hlogY]; field_simp [hy0'.ne',hlog2.ne']
      _ ≤ _ := (div_le_iff₀ hy0').mpr hdivfloor
  have hY' : (319:ℝ)≤Y := by exact_mod_cast hY
  have h0 := roughMass_shell_estimate rs hz Y M N K hY hYN (by linarith : 2*z≤(Y:ℝ)) hM hMN hK hlog319
  have hB1 : 0≤(6*(K:ℝ)/t+1/((t:ℝ)*Real.log 2)^2) := by positivity
  have hB2 : 0≤Real.log (4*(t:ℝ)^3)+1/((t:ℝ)*Real.log 2)^2 := by
    have ht' : (10:ℝ)≤t := by exact_mod_cast ht
    have hp : (1:ℝ)≤(t:ℝ)^3 := one_le_pow₀ (by linarith)
    exact add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hmain1 : z*((Real.log N-Real.log M)/(Real.log M/K)+1/(Real.log M/K)^2) ≤ 3*(6*(K:ℝ)/t+1/((t:ℝ)*Real.log 2)^2) :=
    (mul_le_mul_of_nonneg_left (add_le_add hterm hterm2) hz).trans (mul_le_mul_of_nonneg_right (by linarith : z≤3) hB1)
  have hmain2 : (2*z*(Real.log (Real.log N)-Real.log (Real.log Y)+1/(Real.log Y)^2))/K ≤
      3*(2*(Real.log (4*(t:ℝ)^3)+1/((t:ℝ)*Real.log 2)^2)/K) := by
    have h := (mul_le_mul_of_nonneg_left (add_le_add hterm4 hterm3) (by positivity : 0≤2*z)).trans
      (mul_le_mul_of_nonneg_right (by linarith : 2*z≤2*3) hB2)
    have hd := div_le_div_of_nonneg_right h hK0.le
    convert hd using 1; ring
  refine h0.trans (mul_le_mul_of_nonneg_right ?_ (roughMass_nonneg hz Y N))
  unfold shellErrorBound
  linarith only [hmain1,hmain2]

end
end Kucheriaviy
