module

public import Mathlib.Data.Finset.Card

@[expose] public section


open Finset
namespace GapsetGrowth

/-- A matching of edges represented by ordered endpoints. -/
def IsDisjointMatching {E B : Type*} (s : Finset E) (a b : E → B) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j

/-- In a loopless finite multigraph with maximum degree at most two,
a greedy matching covers at least a third of the edges. -/
theorem greedyMatching {E B : Type*} [DecidableEq E] [DecidableEq B]
    (s : Finset E) (a b : E → B)
    (hloop : ∀ i ∈ s, a i ≠ b i)
    (hdegree : ∀ c : B, (s.filter fun i => a i = c ∨ b i = c).card ≤ 2) :
    ∃ t : Finset E, t ⊆ s ∧ IsDisjointMatching t a b ∧ s.card ≤ 3 * t.card := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases h : s.Nonempty
  · obtain ⟨i, hi⟩ := h
    let F := s.filter fun j => a j = a i ∨ b j = a i
    let G := s.filter fun j => a j = b i ∨ b j = b i
    let U := F ∪ G
    let s' := s \ U
    have hF : F.card ≤ 2 := hdegree (a i)
    have hG : G.card ≤ 2 := hdegree (b i)
    have hiF : i ∈ F := mem_filter.mpr ⟨hi, Or.inl rfl⟩
    have hiG : i ∈ G := mem_filter.mpr ⟨hi, Or.inr rfl⟩
    have hI : 1 ≤ (F ∩ G).card :=
      card_pos.mpr ⟨i, mem_inter.mpr ⟨hiF, hiG⟩⟩
    have hUcard : U.card ≤ 3 := by
      have h := card_union_add_card_inter F G
      change U.card + (F ∩ G).card = F.card + G.card at h
      omega
    have hUs : U ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
    have hs's : s' ⊆ s := sdiff_subset
    have hiU : i ∈ U := mem_union_left _ hiF
    have hi' : i ∉ s' := by simp [s', hiU]
    have hstrict : s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hs's, by
      intro hEq
      exact hi' (hEq.symm ▸ hi)⟩
    obtain ⟨t, hts', hmatch, hcard⟩ := ih s' hstrict
      (fun j hj => hloop j (hs's hj))
      (fun c => (card_le_card (filter_subset_filter _ hs's)).trans (hdegree c))
    have hit : i ∉ t := fun ht => hi' (hts' ht)
    refine ⟨insert i t, insert_subset hi (hts'.trans hs's), ?_, ?_⟩
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with hjEq | hjt
      · subst j
        rcases mem_insert.mp hk with hkEq | hkt
        · subst k
          exact (hjk rfl).elim
        · have hk' : k ∈ s' := hts' hkt
          have hkU : k ∉ U := (mem_sdiff.mp hk').2
          have hkS : k ∈ s := hs's hk'
          have hkF : ¬ (a k = a i ∨ b k = a i) :=
            fun hh => hkU (mem_union_left _ (mem_filter.mpr ⟨hkS, hh⟩))
          have hkG : ¬ (a k = b i ∨ b k = b i) :=
            fun hh => hkU (mem_union_right _ (mem_filter.mpr ⟨hkS, hh⟩))
          exact ⟨Ne.symm (fun hh => hkF (Or.inl hh)),
            Ne.symm (fun hh => hkF (Or.inr hh)),
            Ne.symm (fun hh => hkG (Or.inl hh)),
            Ne.symm (fun hh => hkG (Or.inr hh))⟩
      · rcases mem_insert.mp hk with hkEq | hkt
        · subst k
          have hj' : j ∈ s' := hts' hjt
          have hjU : j ∉ U := (mem_sdiff.mp hj').2
          have hjS : j ∈ s := hs's hj'
          have hjF : ¬ (a j = a i ∨ b j = a i) :=
            fun hh => hjU (mem_union_left _ (mem_filter.mpr ⟨hjS, hh⟩))
          have hjG : ¬ (a j = b i ∨ b j = b i) :=
            fun hh => hjU (mem_union_right _ (mem_filter.mpr ⟨hjS, hh⟩))
          exact ⟨fun hh => hjF (Or.inl hh),fun hh => hjG (Or.inl hh),
            fun hh => hjF (Or.inr hh),fun hh => hjG (Or.inr hh)⟩
        · exact hmatch j hjt k hkt hjk
    · have hsplit : s'.card + U.card = s.card := card_sdiff_add_card_eq_card hUs
      rw [card_insert_of_notMem hit]
      omega
  · have hnil := not_nonempty_iff_eq_empty.mp h
    subst s
    exact ⟨∅, by simp, by simp [IsDisjointMatching], by simp⟩

#print axioms greedyMatching
end GapsetGrowth
