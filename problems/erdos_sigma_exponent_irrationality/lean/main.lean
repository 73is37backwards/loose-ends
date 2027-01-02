module
public import problems.erdos_sigma_exponent_irrationality.lean.CRT
public import problems.erdos_sigma_exponent_irrationality.lean.Series
public import problems.erdos_sigma_exponent_irrationality.lean.Weighted
@[expose] public section

namespace ErdosSigmaExponent

open Finset

/-- Erdős, *On the irrationality of certain series* (1957), p. 212,
the second of the final three series. The sole published premise is the
fixed-modulus density-one divisibility of the divisor-sum function. -/
theorem erdos_1957_sigma_exponent (hdiv : SigmaDivisibility) (t : ℕ) (ht : 1 < t) :
    Irrational (∑' n : ℕ, ((t : ℝ) ^ (n + 1 + ArithmeticFunction.sigma 1 (n + 1)))⁻¹) := by
  change Irrational (series t)
  by_contra h
  obtain ⟨ε,hε,hbound⟩ := rational_tail_lower_bound ht h
  obtain ⟨J,D,hD,hsmall⟩ := weighted_ap_small hdiv ht (ε:=ε/2) (by positivity)
  obtain ⟨M,r,hM,hgrowth⟩ := progression_growth J D
  obtain ⟨K,hK,hweighted⟩ := hsmall M r hM hgrowth
  have heq : ∑ i ∈ range K, tail t (r+M*i) =
       ∑' j : ℕ, (∑ i ∈ range K, (coeff (r+M*i+j+1) : ℝ)) *
          ((t:ℝ)⁻¹)^(j+1) := by
    unfold tail
    simp_rw [sum_mul]
    rw [Summable.tsum_finsetSum (fun i _ => summable_tail ht (r+M*i))]
  have hlower : ε * K ≤ ∑ i ∈ range K, tail t (r+M*i) := by
    calc
      _ = ∑ _i ∈ range K, ε := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun i _ => hbound (r+M*i))
  rw [heq] at hlower
  have hp : (0:ℝ) < ε*K := mul_pos hε (by exact_mod_cast hK)
  linarith

end ErdosSigmaExponent
