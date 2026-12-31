module
public import problems.erdos_0983.lean.growth.Bernoulli
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

theorem bernoulli_failure_bound {v:ℝ} (_hv:0≤v) (hv1:v≤1) (j:ℕ) :
    (1-v)^j*(1+(j:ℝ)*v)≤1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have H : (1-v)*(1+((j:ℝ)+1)*v)≤1+(j:ℝ)*v := by
      nlinarith [mul_nonneg (show 0≤(j:ℝ)+1 by positivity) (sq_nonneg v)]
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left H (pow_nonneg (by linarith) _)).trans ih

theorem bernoulli_atleast_bound {v:ℝ} (hv:0≤v) (hv1:v≤1) (j:ℕ) :
    (j:ℝ)*v/(1+(j:ℝ)*v)≤1-(1-v)^j := by
  apply (div_le_iff₀ (by positivity : 0<1+(j:ℝ)*v)).mpr
  linarith [bernoulli_failure_bound hv hv1 j]

theorem surplus_series (v:ℝ) (m:ℕ) :
    ∑ j∈range m,v*(1-(1-v)^j)=(m:ℝ)*v-1+(1-v)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,pow_succ,Nat.cast_succ]; ring

theorem surplus_uniform_lower {v:ℝ} {m:ℕ} (hm:2≤m) (hv:0≤v) (hv1:v≤1) :
    ((m:ℝ)*v)^2/(4*(1+(m:ℝ)*v))≤(m:ℝ)*v-1+(1-v)^m := by
  rw [←surplus_series]
  have hsum (a:ℕ) : ∑ j∈range a,(j:ℝ)= (a:ℝ)*((a:ℝ)-1)/2 := by
    induction a with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have H : (v^2/(1+(m:ℝ)*v))*∑ j∈range m,(j:ℝ) ≤
      ∑ j∈range m,v*(1-(1-v)^j) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hjm : (j:ℝ)≤m := by exact_mod_cast (mem_range.mp hj).le
    have hden : 0<1+(j:ℝ)*v := by positivity
    have J := div_le_div_of_nonneg_left (show 0≤(j:ℝ)*v by positivity) hden
      (show 1+(j:ℝ)*v≤1+(m:ℝ)*v by gcongr)
    have K := J.trans (bernoulli_atleast_bound hv hv1 j)
    have L := mul_le_mul_of_nonneg_left K hv
    convert L using 1
    ring
  rw [hsum m] at H
  refine le_trans ?_ H
  have hden : 0<1+(m:ℝ)*v := by positivity
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  have hmc : (0:ℝ)≤m := by positivity
  have hineq : ((m:ℝ)*v)^2≤2*v^2*(m:ℝ)*((m:ℝ)-1) := by
    have J : 0≤((m:ℝ)-2)*(m:ℝ)*v^2 := by positivity
    nlinarith
  apply (div_le_iff₀ (by positivity : 0<4*(1+(m:ℝ)*v))).mpr
  rw [show v^2/(1+(m:ℝ)*v)*((m:ℝ)*((m:ℝ)-1)/2)*(4*(1+(m:ℝ)*v))=2*v^2*(m:ℝ)*((m:ℝ)-1) by field_simp [hden.ne']; ring]
  exact hineq

#print axioms surplus_uniform_lower
end Erdos983Intermediate.Growth
