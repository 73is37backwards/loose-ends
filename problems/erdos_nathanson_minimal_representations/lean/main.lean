module
public import problems.erdos_nathanson_minimal_representations.lean.Construction
public import problems.erdos_nathanson_minimal_representations.lean.Count
@[expose] public section
namespace MinimalBasis

/-- For every order at least three, a minimal asymptotic basis of
nonnegative integers with representation count tending to infinity. -/
theorem minimal_basis_many_reps (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, IsMinimalBasis A h ∧
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ≤ reprCount A h n :=
  exists_count_from_extension h (fun k hk e a ha => stage_extend h k hh hk e a ha)

theorem order_three :
    ∃ A : Set ℕ, IsMinimalBasis A 3 ∧
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ≤ reprCount A 3 n :=
  minimal_basis_many_reps 3 (by decide)

theorem order_four :
    ∃ A : Set ℕ, IsMinimalBasis A 4 ∧
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ≤ reprCount A 4 n :=
  minimal_basis_many_reps 4 (by decide)

end MinimalBasis
