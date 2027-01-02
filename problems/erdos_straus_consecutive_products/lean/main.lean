module
public import problems.erdos_straus_consecutive_products.lean.Smooth
public import problems.erdos_straus_consecutive_products.lean.Endpoint
public import problems.erdos_straus_consecutive_products.lean.Minimum
@[expose] public section

namespace ErdosStrausProducts

open scoped Nat

/-- Uniform in n for each fixed k≥6, with an explicit eventual threshold. -/
theorem erdos_straus_upper (hRS : RosserSchoenfeld) (k : ℕ) (hk : 6 ≤ k) :
    ∀ n : ℕ, 2*(k-1)! + k ≤ n → f n k ≤ (k-1)*(n+k)^(k-1) := by
  intro n hn
  obtain ⟨j,hj,hd⟩ := exists_small_part hRS n k hk
  obtain ⟨m,hm,hdiv,hub⟩ := endpoint_construction hk hj hn hd
  exact (f_le_of_later hm hdiv).trans hub

/-- An explicit eventual O_k(n^(k-1)) bound, stronger than the question on p. 64. -/
theorem erdos_straus_polynomial (hRS : RosserSchoenfeld) (k : ℕ) (hk : 6 ≤ k) :
    ∃ C N : ℕ, ∀ n ≥ N, f n k ≤ C*n^(k-1) := by
  refine ⟨(k-1)*2^(k-1),2*(k-1)!+k,?_⟩
  intro n hn
  have hnk : k ≤ n := by omega
  calc
    f n k ≤ (k-1)*(n+k)^(k-1) := erdos_straus_upper hRS k hk n hn
    _ ≤ (k-1)*(2*n)^(k-1) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)
    _ = (k-1)*2^(k-1)*n^(k-1) := by rw [mul_pow]; ac_rfl

/-- The original strict real-exponent question (δ=1/2), for every k>5. -/
theorem erdos_straus_1977 (hRS : RosserSchoenfeld) (k : ℕ) (hk : 5 < k) :
    ∃ N : ℕ, ∀ n ≥ N, (f n k : ℝ) < (n : ℝ)^((k : ℝ)-(1/2 : ℝ)) := by
  refine ⟨max (2*(k-1)!+k) (((k-1)*2^(k-1))^2+1),?_⟩
  intro n hn
  have h1 : 2*(k-1)!+k ≤ n := (le_max_left _ _).trans hn
  have h2 : ((k-1)*2^(k-1))^2+1 ≤ n := (le_max_right _ _).trans hn
  apply real_power_gap (by omega) (by omega)
  exact power_gap (by omega) (by omega) (by omega) (erdos_straus_upper hRS k (by omega) n h1)


end ErdosStrausProducts
