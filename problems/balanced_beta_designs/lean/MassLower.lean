module
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section
namespace BalancedBeta
open Finset
open scoped BigOperators
theorem log_sphere_le_mass {F M : ℕ} (s : ℕ → ℕ) (hF : Squarefree F)
    (hs : ∀ p ∈ F.primeFactors, 0<s p ∧ p^(s p)≤M) :
    Real.log (F:ℝ) ≤ (∑ p ∈ F.primeFactors, (1:ℝ)/(s p:ℝ))*Real.log (M:ℝ) := by
  have H : (F:ℝ) = ∏ p ∈ F.primeFactors, (p:ℝ) := by
    simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) (Nat.prod_primeFactors_of_squarefree hF).symm
  rw [H, Real.log_prod (fun p hp => by have h := (Nat.mem_primeFactors.mp hp).1.pos; positivity), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have hp0 := (Nat.mem_primeFactors.mp hp).1.pos
  have hs0 : (0:ℝ)<(s p:ℝ) := by exact_mod_cast (hs p hp).1
  have hpW : (p:ℝ)^s p≤(M:ℝ) := by exact_mod_cast (hs p hp).2
  have hpPos : (0:ℝ)<(p:ℝ)^s p := by positivity
  have h := Real.log_le_log hpPos hpW
  rw [Real.log_pow] at h
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ hs0).mpr
  simpa [mul_comm] using h
theorem paired_factor_lower {a k r : ℕ} (ha : a≤k) (hw : a*(a+1)≤4*r*k) :
    k*(k+1-4*r) ≤ (k-a)*(k+a+1) := by
  by_cases h : k+1<4*r
  · have H : k+1-4*r=0 := by omega
    simp [H]
  have h1 : k+1-4*r+4*r=k+1 := by omega
  have h2 : k-a+a=k := by omega
  zify at *
  nlinarith
theorem sphere_factor_lower {F k r : ℕ} (a : Fin r → ℕ)
    (ha : ∀ i, a i≤k) (hw : ∀ i, a i*(a i+1)≤4*r*k)
    (he : r.factorial*(r+1).factorial*F =
      (k+1)*∏ i : Fin r, (k-a i)*(k+a i+1)) :
    k^(r+1)*(k+1-4*r)^r ≤ r.factorial*(r+1).factorial*F := by
  have H : ∏ i : Fin r, k*(k+1-4*r) ≤
      ∏ i : Fin r, (k-a i)*(k+a i+1) := by
    exact Finset.prod_le_prod (fun i _ => paired_factor_lower (ha i) (hw i))
  have V : (k)^r*(k+1-4*r)^r ≤ ∏ i : Fin r, (k-a i)*(k+a i+1) := by
    simpa [mul_pow] using H
  rw [he,pow_succ]
  calc
    k^r*k*(k+1-4*r)^r = k*(k^r*(k+1-4*r)^r) := by ring
    _ ≤ k*(∏ i : Fin r, (k-a i)*(k+a i+1)) := Nat.mul_le_mul_left k V
    _ ≤ (k+1)*∏ i : Fin r, (k-a i)*(k+a i+1) :=
      Nat.mul_le_mul_right _ (by omega)
end BalancedBeta
