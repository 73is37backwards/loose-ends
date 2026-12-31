module
public import problems.erdos_0983.lean.growth.WideMargins
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology
theorem wide_union_scalar_gate {P Q d m D T:ℕ} {K v budget:ℝ}
    (hP:0<P) (hQ:0<Q) (hQP:Q≤P) (hm:4*P≤m) (hD:0<D)
    (hv:0<v) (hT:T≤16*D*Q)
    (hvlog:log v=(d:ℝ)*log K-min (budget-log (P:ℝ)-log (Q:ℝ)) ((d:ℝ)*log (2*(Q:ℝ))))
    (hmargin:2*(log (m:ℝ)+(d:ℝ)*log K-budget+budget/((d:ℝ)+2)-(d:ℝ)*log 2)>
        2*(log 4096+log (D:ℝ))) :
    (T:ℝ)<(((m-2*P:ℕ):ℝ)*v)^2/(8*(2*(P:ℝ)+(m:ℝ)*v)) := by
  have hmpos : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hmpos
  have hPR : 0<(P:ℝ) := by exact_mod_cast hP
  have hQR : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hDR : 0<(D:ℝ) := by exact_mod_cast hD
  have hQP' : log (Q:ℝ)≤log (P:ℝ) := Real.log_le_log hQR (by exact_mod_cast hQP)
  have H := poly_min_loss_dyadic (X:=budget) d hQP'
  rw [mul_div_assoc] at H
  rw [Real.log_mul (by norm_num) hQR.ne',add_comm (log (2:ℝ))] at hvlog
  have hE : log ((m:ℝ)*v)=log (m:ℝ)+log v := Real.log_mul hmR.ne' hv.ne'
  have htwo : 2*(log 4096+log (D:ℝ))<
      2*log ((m:ℝ)*v)-log (P:ℝ)-log (Q:ℝ) := by
    rw [hE,hvlog]
    calc
      _ < 2*(log (m:ℝ)+(d:ℝ)*log K-budget+budget/((d:ℝ)+2)-(d:ℝ)*log 2) := hmargin
      _ ≤ _ := by linarith only [H]
  have hone : log 4096+log (D:ℝ)<log ((m:ℝ)*v)-log (Q:ℝ) := by linarith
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

#print axioms wide_union_scalar_gate
end Erdos983Intermediate.Growth
