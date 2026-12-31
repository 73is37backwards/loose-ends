module
public import problems.dense_cyclic_sums.lean.MarkedSelection

@[expose] public section

namespace DenseCyclicSums

/-- Exponential decay beats a fixed polynomial, with a threshold independent of
all choices of local objects and their finite ambient space. -/
theorem marking_union_threshold (K c : ℝ) (hc : 0 < c) (d : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → K*(n:ℝ)^d*Real.exp (-(c*(n:ℝ))) < 1/2 := by
  let r : ℝ := ((d+1).factorial : ℝ)
  have hr : 0 < r := by unfold r; exact_mod_cast Nat.factorial_pos _
  obtain ⟨B,hB⟩ := exists_nat_gt (max (1:ℝ) (2*K*r/c^(d+1)))
  refine ⟨B,?_⟩
  intro n hn
  have hnr : (B:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith [le_max_left (1:ℝ) (2*K*r/c^(d+1))]
  have hgt : 2*K*r/c^(d+1) < (n:ℝ) := lt_of_lt_of_le ((le_max_right _ _).trans_lt hB) hnr
  have hh : 2*K*r < (n:ℝ)*c^(d+1) := (div_lt_iff₀ (pow_pos hc _)).mp hgt
  have hx : 0 ≤ c*(n:ℝ) := mul_nonneg hc.le hnpos.le
  have hpow : (c*(n:ℝ))^(d+1)/r ≤ Real.exp (c*(n:ℝ)) := by
    change (c*(n:ℝ))^(d+1)/((d+1).factorial:ℝ) ≤ _
    exact le_trans (Finset.single_le_sum (f := fun i : ℕ => (c*(n:ℝ))^i / (i.factorial:ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (show d+1 < d+2 by omega)))
      (Real.sum_le_exp_of_nonneg hx (d+2))
  have hbig : 2*K*(n:ℝ)^d < Real.exp (c*(n:ℝ)) := by
    apply lt_of_lt_of_le _ hpow
    apply (lt_div_iff₀ hr).2
    rw [mul_pow,pow_succ (n:ℝ)]
    have HM := mul_lt_mul_of_pos_right hh (pow_pos hnpos d)
    nlinarith only [HM]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).2 (by linarith)

/-- The size of the form catalogue may be bounded by `K n^d`; the marking
conclusion is then available for every sufficiently large n whenever the
family-count contribution is at most one half. -/
theorem marking_budget_threshold (β : ℝ) (hβ : 0 < β) (N d : ℕ) (K : ℝ) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → ∀ f : ℕ, (f:ℝ) ≤ K*(n:ℝ)^d →
      ∀ a : ℝ, a ≤ 1/2 → a+(f:ℝ)*Real.exp (-(β^(2*N+1)*(n:ℝ))/8) < 1 := by
  obtain ⟨B,hB⟩ := marking_union_threshold K (β^(2*N+1)/8) (by positivity) d
  refine ⟨B,?_⟩
  intro n hn f hf a ha
  have h := hB n hn
  have he : -(β^(2*N+1)/8*(n:ℝ)) = -(β^(2*N+1)*(n:ℝ))/8 := by ring
  rw [he] at h
  have hle := mul_le_mul_of_nonneg_right hf (Real.exp_nonneg (-(β^(2*N+1)*(n:ℝ))/8))
  linarith

end DenseCyclicSums
