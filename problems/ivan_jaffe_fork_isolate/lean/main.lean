module

public import problems.ivan_jaffe_fork_isolate.lean.pack
public import problems.ivan_jaffe_fork_isolate.lean.tokens
public import problems.ivan_jaffe_fork_isolate.lean.split
public import problems.ivan_jaffe_fork_isolate.lean.upper

/-! The exact induced saturation number of the fork plus an isolated point. -/

@[expose] public section


namespace VHat
variable {α : Type*} [DecidableEq α]

theorem interval_lower {L H : Finset α} {F : Finset (Finset α)}
    (h : Sat L H F) (lh : L ≤ H) (dim : 2 ≤ H.card - L.card) :
    H.card - L.card + 2 ≤ F.card := by
  apply lower_from_inseparable _ L H F h lh dim
  intro L H F h lh ns dim
  have lth : L < H := lt_of_le_of_ne lh (fun e => by simp [e] at dim)
  obtain ⟨M,atM,_,⟨pack⟩⟩ := exists_pack h ns (h.right_mem lh) lth
  have hdim : 2 ≤ (H \ L).card := by simpa [Finset.card_sdiff_of_subset lh] using dim
  simpa [Finset.card_sdiff_of_subset lh] using pack.lower_bound h ns hdim atM (h.left_mem lh)

/-- The literal minimum of all cardinalities of inclusion-maximal induced-fork-plus-
isolated-point-free families in the Boolean interval. -/
theorem exact_interval {L H : Finset α} (lh : L ≤ H) (dim : 2 ≤ H.card - L.card) :
    IsLeast {k : ℕ | ∃ F : Finset (Finset α), Sat L H F ∧ F.card = k}
      (H.card - L.card + 2) := by
  obtain ⟨sat,hcard⟩ := coat_upper lh dim
  refine ⟨⟨_,sat,hcard⟩,?_⟩
  rintro k ⟨F,hF,rfl⟩
  exact interval_lower hF lh dim

/-- The exact induced saturation number in the Boolean lattice on [n] is n+2
    for every n≥2. The extensional definition of the minimum makes existence
    and the universal lower bound part of the same public statement. -/
theorem fork_isolate_exact (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {k : ℕ | ∃ F : Finset (Finset (Fin n)),
        Sat ∅ Finset.univ F ∧ F.card = k} (n+2) := by
  have dim : 2 ≤ (Finset.univ : Finset (Fin n)).card - (∅ : Finset (Fin n)).card := by simpa
  simpa using exact_interval (L := (∅ : Finset (Fin n))) (H := Finset.univ) (by simp) dim

end VHat
