module

public import problems.li_xu_gerbner_liu_unique_diamond.lean.classification
public import problems.li_xu_gerbner_liu_unique_diamond.lean.literal

/-!
# Uniquely diamond-saturated graphs

All graphs here are ordinary finite simple graphs. A diamond copy is a
chosen five-edge subgraph on four distinct vertices; the host may also
contain the sixth edge. Order at least four is the nontriviality convention.
-/

@[expose] public section

namespace UniqueDiamond

/-- Li–Xu–Gerbner–Liu, Conjecture 1.1: unique non-induced diamond
    saturation at order at least four characterizes the paw and the
    triangle-free strongly regular graphs with codegree two on nonedges. -/
theorem actualUnique_iff_paw_or_stronglyRegularTwo {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 4 ≤ Fintype.card V) :
    ActualUnique G ↔ Paw G ∨ StronglyRegularTwo G :=
  (actualUnique_iff_local G).trans (local_iff_paw_or_stronglyRegularTwo G hcard)


/-- The noncomplete, nonempty strongly regular alternative in the source. -/
def SourceStronglyRegularTwo {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  StronglyRegularTwo G ∧ (∃ x y, G.Adj x y) ∧ (∃ x y, x ≠ y ∧ ¬ G.Adj x y)

theorem stronglyRegularTwo_guards {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 4 ≤ Fintype.card V)
    (hr : StronglyRegularTwo G) : SourceStronglyRegularTwo G := by
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card V by omega)
  refine ⟨hr, ?_, ?_⟩
  · by_contra hn
    have noadj (a b : V) : ¬ G.Adj a b := fun h => hn ⟨a,b,h⟩
    have ht := hr.2.2 x y hxy (noadj x y)
    have emp : commonNbrs G x y = ∅ := by
      ext t
      simp [commonNbrs, noadj]
    simp [emp] at ht
  · by_contra hn
    have adj_of_ne (a b : V) (hab : a ≠ b) : G.Adj a b := by
      by_contra ha
      exact hn ⟨a,b,hab,ha⟩
    have hlt : ({x,y} : Finset V).card < (Finset.univ : Finset V).card := by
      simp [hxy]
      omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hxz : x ≠ z := by
      intro he
      subst z
      simp at hz
    have hyz : y ≠ z := by
      intro he
      subst z
      simp at hz
    have hmem : z ∈ commonNbrs G x y := by
      simp [commonNbrs, adj_of_ne x z hxz, adj_of_ne y z hyz]
    have hpos := Finset.card_pos.mpr ⟨z,hmem⟩
    have hzero := hr.2.1 x y (adj_of_ne x y hxy)
    omega

/-- Literal Conjecture 1.1, including the source's noncomplete and nonempty
    conventions in the strongly regular branch. -/
theorem conjecture11 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 4 ≤ Fintype.card V) :
    ActualUnique G ↔ Paw G ∨ SourceStronglyRegularTwo G := by
  rw [actualUnique_iff_paw_or_stronglyRegularTwo G hcard]
  constructor
  · exact Or.imp id (stronglyRegularTwo_guards G hcard)
  · exact Or.imp id And.left

end UniqueDiamond
