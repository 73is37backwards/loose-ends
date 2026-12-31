module
public import problems.erdos_0983.lean.growth.WideUnionScalar
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem middle_zero_base {a:ℝ} (ha : a≤1/2) {d:ℕ} (hd:1≤d) :
    0≤a+(d:ℝ)*(2/3-a)-1+1/((d:ℝ)+2) := by
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  have hp : 0<(d:ℝ)+2 := by positivity
  have hA := mul_nonneg (show 0≤(d:ℝ)-1 by linarith) (show 0≤1/2-a by linarith)
  have HB : 0≤(d:ℝ)/6-1/2+1/((d:ℝ)+2) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    field_simp [hp.ne']
    nlinarith [mul_nonneg (show 0≤(d:ℝ)-1 by linarith) (show 0≤(d:ℝ)-0 by linarith)]
  linarith

theorem middle_union_base {a:ℝ} (ha : 1/3≤a) (ha' : a≤1/2) {d:ℕ} (hd:2≤d) :
    0≤a-2*(1-a)+2*(1-a)/((d:ℝ)+2)+(d:ℝ)*(3/4-5*a/4) := by
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have hp : 0<(d:ℝ)+2 := by positivity
  have hA := mul_nonneg (show 0≤(d:ℝ)-2 by linarith) (show 0≤3/4-5*a/4-1/8 by linarith)
  have hden : 0≤(d:ℝ)-2 := by linarith
  have Hcoef : (d:ℝ)-2≥0 := hden
  have H : (1-a)*(1/2-2/((d:ℝ)+2))≤((d:ℝ)-2)/8 := by
    rw [show (1/2-2/((d:ℝ)+2))=((d:ℝ)-2)/(2*((d:ℝ)+2)) by field_simp [hp.ne']; ring]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    apply (mul_le_mul_iff_right₀ (show 0<2*((d:ℝ)+2) by positivity)).mp
    field_simp [hp.ne']
    nlinarith only [mul_nonneg hden (show 0≤a by linarith),
      mul_nonneg hden hden]
  calc
    0 ≤ ((d:ℝ)-2)*(3/4-5*a/4)-(1-a)*(1/2-2/((d:ℝ)+2)) := by nlinarith only [hA,H]
    _ = _ := by ring

/-- Sufficient density gate for the special three-prime union loss. -/
theorem middle_three_scalar_gate {m P Q D T:ℕ} {v:ℝ}
    (hm:4*P≤m) (hP:0<P) (hQ:0<Q) (hQP:Q≤P) (hD:0<D) (hv:0<v)
    (hT:T≤16*D*Q)
    (hmargin:log 4096+log (D:ℝ) <
      log ((m:ℝ)*v)-(log (P:ℝ)+log (Q:ℝ))/2) :
    (T:ℝ)<(((m-2*P:ℕ):ℝ)*v)^2/(8*(2*(P:ℝ)+(m:ℝ)*v)) := by
  have hmpos : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hmpos
  have hPR : 0<(P:ℝ) := by exact_mod_cast hP
  have hQR : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hDR : 0<(D:ℝ) := by exact_mod_cast hD
  have hQP' : log (Q:ℝ)≤log (P:ℝ) := Real.log_le_log hQR (by exact_mod_cast hQP)
  have hlogD : 0≤log (D:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤D by omega))
  have hlogC : 0≤log (4096:ℝ) := Real.log_nonneg (by norm_num)
  apply poly_surplus_scalar hm hP hQ hD hv hT
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hPR.ne',Real.log_mul (by positivity) hQR.ne',
      Real.log_mul (by norm_num) hDR.ne',Real.log_pow]
    norm_num
    linarith
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hQR.ne',Real.log_mul (by norm_num) hDR.ne']
    linarith

noncomputable def middleTripleWeight (n B P Q:ℕ) (K:ℝ) : ℝ :=
  K*exp ((log (P:ℝ)+log (Q:ℝ))/2-(3*log (n:ℝ)-log (B:ℝ))/4)

theorem middle_triple_weight_log {n B P Q:ℕ} {K:ℝ} (hK:0<K) :
    log (middleTripleWeight n B P Q K)=
      log K+(log (P:ℝ)+log (Q:ℝ))/2-(3*log (n:ℝ)-log (B:ℝ))/4 := by
  unfold middleTripleWeight
  rw [Real.log_mul hK.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem middle_triple_density_gate {n B m P Q D T:ℕ} {K:ℝ}
    (hm:4*P≤m) (hP:0<P) (hQ:0<Q) (hQP:Q≤P) (hD:0<D) (hK:0<K)
    (hT:T≤16*D*Q)
    (hmargin:log 4096+log (D:ℝ)<log (m:ℝ)+log K-(3*log (n:ℝ)-log (B:ℝ))/4) :
    (T:ℝ)<(((m-2*P:ℕ):ℝ)*middleTripleWeight n B P Q K)^2/
      (8*(2*(P:ℝ)+(m:ℝ)*middleTripleWeight n B P Q K)) := by
  have hv : 0<middleTripleWeight n B P Q K := by unfold middleTripleWeight; positivity
  apply middle_three_scalar_gate hm hP hQ hQP hD hv hT
  rw [Real.log_mul (show (m:ℝ)≠0 by exact_mod_cast (show m≠0 by omega)) hv.ne',middle_triple_weight_log hK]
  linarith

#print axioms middle_zero_base
#print axioms middle_union_base
#print axioms middle_triple_density_gate
end Erdos983Intermediate.Growth
