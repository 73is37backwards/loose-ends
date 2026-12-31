module
public import problems.pomerance_prime_support.lean.Published
public import problems.pomerance_prime_support.lean.Quantitative

@[expose] public section

namespace Pomerance

open Filter

/-- The refined finite prime-support bound holds for every sufficiently
large prime p and its next prime q, in Pomerance's original convention. -/
theorem eventual_square_bound : ∃ N : ℕ, ∀ p ≥ N, ∀ q : ℕ,
    Nat.Prime p → Nat.Prime q → p < q →
    (∀ l, p < l → Nat.Prime l → q ≤ l) →
    originalF ((p*p).primeCounting+1) (p*p) ≤
      p.primeCounting+(p*p/q).primeCounting := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_primeCounting_square
  refine ⟨N,?_⟩
  intro p hpN q hp hq hpq hnext
  exact (originalF_le_f (p*p)).trans (square_f_bound hp hq hpq hnext (hN p hpN))

end Pomerance
