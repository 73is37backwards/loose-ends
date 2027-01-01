module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Reservoir
public import problems.erdos_nathanson_squarefree_oscillation.lean.Density
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators

/-- Deleting a reservoir does not lower a host's lower density below one half. -/
theorem dense_diff_reservoir {h : ℕ} (hh : 2≤h) {E X : Set ℕ} (hd : Dense E)
    (hr : Reservoir h X) : Dense (E \ X) := by
  classical
  obtain ⟨δ,hδ,N,hN⟩ := hd
  let ε := (δ-1/2)/2
  have he : 0<ε := by dsimp [ε]; linarith
  obtain ⟨M,hM⟩ := hr.2.2.2 0 ε he
  refine ⟨δ-ε,by dsimp [ε]; linarith,max N M,?_⟩
  intro n hn
  have hNn := hN n ((le_max_left _ _).trans hn)
  have hMn := hM n ((le_max_right _ _).trans hn)
  simp only [Nat.cast_zero, add_zero] at hMn
  have hsmall : ((initialSegment X n).card : ℝ) ≤ ε*n := by
    apply le_trans ?_ hMn
    by_cases hz : (initialSegment X n).card=0
    · simp [hz]
    · have hpos : (1:ℝ) ≤ (initialSegment X n).card := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
      simpa only [pow_one] using (pow_le_pow_right₀ hpos (show 1≤h-1 by omega))
  have hsub : initialSegment E n ⊆ initialSegment (E \ X) n ∪ initialSegment X n := by
    intro x hx
    have H := Finset.mem_filter.mp hx
    by_cases hX : x∈X
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨H.1,hX⟩))
    · apply Finset.mem_union.mpr
      left
      simp only [initialSegment, Finset.mem_filter, Set.mem_sdiff]
      exact ⟨H.1,H.2,hX⟩
  have hcard : ((initialSegment E n).card:ℝ) ≤ (initialSegment (E \ X) n).card + (initialSegment X n).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-- Two disjoint sparse reservoirs in the same dense host; either complement retains density. -/
theorem two_reservoirs {h : ℕ} (hh : 2≤h) {E : Set ℕ} (hd : Dense E)
    (J : JansonHalf) (ET : PublishedETModel h) :
    ∃ X Y : Set ℕ, X⊆E ∧ Y⊆E ∧ Disjoint X Y ∧ Reservoir h X ∧ Reservoir h Y ∧
      Dense (E \ X) ∧ Dense (E \ Y) := by
  obtain ⟨X,hX,hRX⟩ := reservoir_for_dense_host hh (dense_balanced E h hh hd) J ET
  have hdX := dense_diff_reservoir hh hd hRX
  obtain ⟨Y,hY,hRY⟩ := reservoir_for_dense_host hh (dense_balanced (E \ X) h hh hdX) J ET
  refine ⟨X,Y,hX,(hY.trans Set.sdiff_subset),?_,hRX,hRY,hdX,dense_diff_reservoir hh hd hRY⟩
  exact Set.disjoint_left.mpr (fun x hx hy => (hY hy).2 hx)

end SquarefreeOscillation
