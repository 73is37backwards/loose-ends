module
public import problems.erdos_nathanson_squarefree_oscillation.lean.PartitionMain
@[expose] public section

namespace SquarefreeOscillation

/-- The dense-host theorem preserves exact basis status under every finite exchange
    in the whole ambient set of nonnegative integers. Both statuses occur in one partition. -/
theorem dense_host_oscillation {h : ℕ} (hh : 3 ≤ h) {E : Set ℕ} (hd : Dense E)
    (J : JansonHalf) (ET : PublishedETModel h) (s : ℕ) (hs : s ≤ 1) :
    ∃ A : Set ℕ, A ⊆ E ∧ Oscillation h s A := by
  obtain ⟨A,B,hU,_,hA,hB⟩ := dense_host_partition hh hd J ET
  by_cases h0 : s=0
  · subst s
    exact ⟨B,hU ▸ Set.subset_union_right,hB⟩
  · have h1 : s=1 := by omega
    subst s
    exact ⟨A,hU ▸ Set.subset_union_left,hA⟩

/-- Both absolute oscillation statuses occur inside the positive squarefree integers, for every h≥3. -/
theorem squarefree_oscillation (h : ℕ) (hh : 3 ≤ h) (J : JansonHalf) (ET : PublishedETModel h)
    (s : ℕ) (hs : s ≤ 1) : ∃ A : Set ℕ, A ⊆ {n : ℕ | 0<n ∧ Squarefree n} ∧ Oscillation h s A :=
  dense_host_oscillation hh squarefree_dense J ET s hs

/-- Literal final question of Erdős–Nathanson (1979), §5 p.207, with absolute maximality. -/
theorem erdos_nathanson_1979 (h : ℕ) (hh : 3 ≤ h) (J : JansonHalf) (ET : PublishedETModel h) :
    (∃ A : Set ℕ, A ⊆ {n : ℕ | 0<n ∧ Squarefree n} ∧ IsMinimalBasis h A) ∧
    (∃ A : Set ℕ, A ⊆ {n : ℕ | 0<n ∧ Squarefree n} ∧ IsMaximalNonbasis h A) := by
  obtain ⟨A,hA,hAosc⟩ := squarefree_oscillation h hh J ET 1 le_rfl
  obtain ⟨B,hB,hBosc⟩ := squarefree_oscillation h hh J ET 0 (by decide)
  exact ⟨⟨A,hA,minimal_of_oscillation hAosc⟩,⟨B,hB,maximal_of_oscillation hBosc⟩⟩

/-- First two higher-order oscillation questions in Nathanson (2015), p.142.
    They follow from the stronger simultaneous partition theorem. -/
theorem nathanson_2015_first_two (h : ℕ) (hh : 3≤h) (J : JansonHalf) (ET : PublishedETModel h) :
    (∃ A : Set ℕ, IsMinimalBasis h A ∧ ∀ x∈A, IsMaximalNonbasis h (A \ {x})) ∧
    (∃ B : Set ℕ, IsMaximalNonbasis h B ∧ ∀ x∉B, IsMinimalBasis h (B ∪ {x})) := by
  obtain ⟨A,_,hA⟩ := squarefree_oscillation h hh J ET 1 le_rfl
  obtain ⟨B,_,hB⟩ := squarefree_oscillation h hh J ET 0 (by decide)
  exact ⟨⟨A,minimal_of_oscillation hA,deletion_maximal hA⟩,⟨B,maximal_of_oscillation hB,addition_minimal hB⟩⟩

end SquarefreeOscillation
