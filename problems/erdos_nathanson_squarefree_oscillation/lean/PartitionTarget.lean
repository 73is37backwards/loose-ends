module
public import problems.erdos_nathanson_squarefree_oscillation.lean.PartitionStep
public import problems.erdos_nathanson_squarefree_oscillation.lean.PartitionTargetCore
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators

/-- The selected target of one color responds exactly to its prescribed finite exchanges. -/
theorem PartStep.target {h : ℕ} {E : Set ℕ} {X : Bool → Set ℕ}
    {st : PartState E X} {c : Bool} {I J : Finset ℕ} (hh : 1≤h)
    (p : PartStep h st c (I ∪ (((Finset.range (st.last+1)) \ st.part c) \ J)))
    (hXE : ∀ c, X c ⊆ E) (hDisj : ∀ c, Disjoint (X c) (X (!c)))
    (hI : I ⊆ st.part c) (F G : Finset ℕ)
    (hF : ∀ x∈F, x ≤ st.last) (hG : ∀ x∈G, x ≤ st.last) (hG' : Disjoint G (st.part c)) :
    Represents h (((↑((p.next hXE hDisj).part c) : Set ℕ) \ ↑F) ∪ ↑G) p.w ↔
    (∃ x∈I, x∉F) ∨ ∃ x∈G, x∉J := by
  classical
  apply generic_partition_target hh p.Bprev p.large (fun x hx => (st.mem_spec hx).2) hI p.pkt
    (fun x hx => p.next_part_le hXE hDisj c hx) ?_ ?_ ?_ F G hF hG hG'
  · intro x hx hnew
    rcases (p.next_own_new hXE hDisj hx).mp hnew with H|H
    · exact Or.inl H.1
    · obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp H
      exact Or.inr ⟨b,hb⟩
  · intro x hx hsup hpart
    have hgt := p.Bprev.trans_lt hx
    have hdel : x∈p.del := Finset.mem_filter.mpr ⟨hsup,hx⟩
    rcases (p.next_own_new hXE hDisj hgt).mp hpart with H|H
    · exact H.2.2 hdel
    · obtain ⟨t,ht,hxt⟩ := Finset.mem_biUnion.mp hsup
      have hxX : x∈X c := by
        have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1 hxt
        exact (Finset.mem_filter.mp hs).2
      exact (p.add_spec H).2.1 hxX
  · intro b x hx
    have H : x∈p.add := Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hx⟩
    have hgt := p.Bprev.trans_lt (p.add_spec H).2.2.2.1
    exact (p.next_own_new hXE hDisj hgt).mpr (Or.inr H)

end SquarefreeOscillation
