module
public import problems.erdos_erdelyi_markov_gap.lean.Core
public import problems.erdos_erdelyi_markov_gap.lean.CoeffBound

@[expose] public section
namespace MarkovGap
open Polynomial Finset Filter Topology
open scoped BigOperators
noncomputable section

def chebLift (n : ℕ) (a : ℕ→ℂ) : ℂ[X] :=
  ∑ j∈range (n+1), if j=0 then C (a j)*X^n else C (a j/2)*(X^(n-j)+X^(n+j))

theorem lift_eq_chebLift {n : ℕ} {p : ℂ[X]} {a : ℕ→ℂ} (hdeg:p.natDegree≤n)
    (ha:p=∑j∈range (n+1),C (a j)*cheb j) : liftPoly n p=chebLift n a := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ)))
  intro w hw
  have hw0 : w≠0 := by simpa using hw.2
  change (liftPoly n p).eval w=(chebLift n a).eval w
  rw [lift_eval hdeg hw0,ha,Polynomial.eval_finsetSum,mul_sum,chebLift,Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro j hj
  have hnj : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [eval_mul,eval_C]
  rw [cheb_joukowski j hw0]
  by_cases hj0 : j=0
  · subst j
    simp
    ring
  · rw [ite_eq_right hj0]
    simp only [eval_mul,eval_C,eval_pow,eval_X,eval_add]
    have hp : w^n*(w⁻¹)^j=w^(n-j) := by
      rw [show w^n=w^(n-j)*w^j by rw [←pow_add,Nat.sub_add_cancel hnj],inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hw0),mul_one]
    rw [pow_add]
    linear_combination a j / 2 * hp

theorem chebLift_coeff_low {n k:ℕ} (a : ℕ→ℂ) (hk0:0<k) (hk:k≤n) :
    (chebLift n a).coeff (n-k)=a k/2 := by
  rw [chebLift,finsetSum_coeff]
  rw [sum_eq_single k]
  · rw [ite_eq_right (by omega : k≠0),coeff_C_mul,coeff_add,coeff_X_pow_self,
        coeff_X_pow,ite_eq_right (by omega : n-k≠n+k),add_zero,mul_one]
  · intro j hj hjk
    have hjn : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases hj0 : j=0
    · subst j
      rw [ite_eq_left rfl,coeff_C_mul,coeff_X_pow,ite_eq_right (by omega : n-k≠n),mul_zero]
    · rw [ite_eq_right hj0,coeff_C_mul,coeff_add,coeff_X_pow,coeff_X_pow,
          ite_eq_right (by omega : n-k≠n-j),ite_eq_right (by omega : n-k≠n+j),add_zero,mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem lift_cheb_coeff {n k:ℕ}{p:ℂ[X]}{a:ℕ→ℂ} (hdeg:p.natDegree≤n)
    (ha:p=∑j∈range (n+1),C (a j)*cheb j) (hk0:0<k) (hk:k≤n) :
    (liftPoly n p).coeff (n-k)=a k/2 := by
  rw [lift_eq_chebLift hdeg ha,chebLift_coeff_low a hk0 hk]

theorem cheb_coeff_bound {n:ℕ}{p:ℂ[X]}{a:ℕ→ℂ} (hdeg:p.natDegree≤n)
    (ha:p=∑j∈range (n+1),C (a j)*cheb j) {s M:ℝ} (hs:0<s) (hM:0≤M)
    (hcircle:∀w:ℂ,‖w‖=s→‖(liftPoly n p).eval w‖≤M) {k:ℕ}(hk0:0<k)(hk:k≤n) :
    ‖a k‖≤2*s^(-((n-k:ℕ):ℝ))*M := by
  have h := coeff_bound_of_circle hs hM hcircle (n-k)
  rw [lift_cheb_coeff hdeg ha hk0 hk,norm_div,Complex.norm_ofNat] at h
  rw [Real.rpow_neg hs.le,Real.rpow_natCast]
  calc
    ‖a k‖ ≤ 2*(M/s^(n-k)) := by linarith
    _ = _ := by ring

end
end MarkovGap
