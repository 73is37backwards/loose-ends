module
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section
open Finset Set
open scoped BigOperators
namespace PrimeOccupation
noncomputable section

def cosinePolynomial (k:ℕ) (u:ℝ) : ℝ :=
  ∑ j∈range k,(-1:ℝ)^j*u^(2*j)/(Nat.factorial (2*j):ℝ)

theorem cosine_derivative_sum (k:ℕ) (u:ℝ) :
    (∑j∈range (2*k),((j.factorial:ℝ)⁻¹*u^j)*iteratedDeriv j Real.cos 0)=
      cosinePolynomial k u := by
  induction k with
  | zero=>simp [cosinePolynomial]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    simp only [Real.iteratedDeriv_odd_cos,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply,Real.sin_zero,mul_zero,add_zero,Real.iteratedDeriv_even_cos,
      Real.cos_zero,mul_one,cosinePolynomial,sum_range_succ]
    ring

/-- Global Taylor error for cosine, requiring only an even absolute moment. -/
theorem cosinePolynomial_error (k:ℕ) (hk:0<k) (u:ℝ) :
    |Real.cos u-cosinePolynomial k u|≤|u|^(2*k)/(Nat.factorial (2*k):ℝ) := by
  by_cases hu:u=0
  · subst u
    have H:cosinePolynomial k 0=1 := by
      unfold cosinePolynomial
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj
        have hj' : 2*j≠0:=by omega
        simp [zero_pow hj']
      · exact fun h=>False.elim (h (mem_range.mpr hk))
    simp [H]; positivity
  · have hneq: (0:ℝ)≠u := Ne.symm hu
    let s:=uIcc 0 u
    have hs:UniqueDiffOn ℝ s:=uniqueDiffOn_uIcc hneq
    obtain ⟨v,hv,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv
      (f:=Real.cos) (x₀:=0) (x:=u) (n:=2*k-1) hneq Real.contDiff_cos.contDiffOn
    have H:2*k-1+1=2*k:=by omega
    rw [H,sub_zero] at he
    have hpoly:taylorWithinEval Real.cos (2*k-1) s 0 u=cosinePolynomial k u := by
      rw [taylor_within_apply,H]
      simp only [sub_zero,smul_eq_mul]
      have hzero : (0:ℝ)∈s:=left_mem_uIcc
      simp_rw [iteratedDerivWithin_eq_iteratedDeriv hs Real.contDiff_cos.contDiffAt hzero]
      exact cosine_derivative_sum k u
    change Real.cos u-taylorWithinEval Real.cos (2*k-1) s 0 u=
      iteratedDeriv (2*k) Real.cos v*u^(2*k)/(Nat.factorial (2*k):ℝ) at he
    rw [hpoly] at he
    rw [he,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity:0≤(Nat.factorial (2*k):ℝ))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.abs_iteratedDeriv_cos_le_one (2*k) v) (pow_nonneg (abs_nonneg _) _)

#print axioms cosinePolynomial_error
end
end PrimeOccupation

