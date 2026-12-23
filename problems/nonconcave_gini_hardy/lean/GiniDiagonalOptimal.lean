module
public import problems.nonconcave_gini_hardy.lean.GiniDiagonal
public import problems.nonconcave_gini_hardy.lean.HardyInfiniteOptimal

set_option warningAsError true
@[expose] public section

open Set
open scoped BigOperators

namespace GiniHardy

/-- Prefix-locality of the diagonal Gini mean. -/
theorem Gdiag_prefix_congr (u : ℝ) (x y : ℕ → ℝ) (n : ℕ)
    (hxy : ∀ i<n, x i = y i) : Gdiag u x n = Gdiag u y n := by
  have hS : S u x n = S u y n := by
    unfold S
    apply Finset.sum_congr rfl
    intro i hi
    rw [hxy i (Finset.mem_range.mp hi)]
  have hL : L u x n = L u y n := by
    unfold L
    apply Finset.sum_congr rfl
    intro i hi
    rw [hxy i (Finset.mem_range.mp hi)]
  unfold Gdiag
  rw [hL, hS]

/-- Exact optimal (least) finite Hardy constant on the negative diagonal. -/
theorem optimal_diagonal_finite {u : ℝ} (hu : 0 < u) :
    IsLeast {M : ℝ | ∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → ∀ N : ℕ,
      ∑ i ∈ Finset.range N, Gdiag u x (i+1) ≤ M * ∑ i ∈ Finset.range N, x i}
      (Cdiag u) := by
  constructor
  · intro x hx N
    exact finite_diagonal_bound hu x hx N
  · intro M hM
    apply diagonal_sharp_of_power hu _ hM
    intro v hv c hc
    exact finite_constant_lower hu hv hc

/-- Infinite Hardy inequality for diagonal Gini means. -/
theorem infinite_diagonal_bound {u : ℝ} (hu : 0 < u)
    (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (hs : Summable x) :
    Summable (fun i => Gdiag u x (i+1)) ∧
      (∑' i, Gdiag u x (i+1)) ≤ Cdiag u * (∑' i, x i) := by
  exact infinite_of_finite (fun i => (hx i).le)
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le hs
    (finite_diagonal_bound hu x hx)

/-- Least constant in the infinite Hardy inequality for the negative diagonal,
including summability of the means. -/
theorem optimal_diagonal_infinite {u : ℝ} (hu : 0 < u) :
    IsLeast {M : ℝ | ∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → Summable x →
      Summable (fun i => Gdiag u x (i+1)) ∧
      (∑' i, Gdiag u x (i+1)) ≤ M * (∑' i, x i)} (Cdiag u) := by
  constructor
  · intro x hx hs
    exact infinite_diagonal_bound hu x hx hs
  · intro M hM
    apply (optimal_diagonal_finite hu).2
    intro x hx N
    exact finite_of_infinite_bound (Gdiag u) M
      (fun _ _ _ => (Real.exp_pos _).le) (Gdiag_prefix_congr u) hM x hx N

end GiniHardy
