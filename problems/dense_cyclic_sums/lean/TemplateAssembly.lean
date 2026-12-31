module
public import problems.dense_cyclic_sums.lean.TemplateBudget
public import problems.dense_cyclic_sums.lean.UniformTemplateInputs

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {P ι G C : Type*} [DecidableEq P] [DecidableEq ι] [DecidableEq G] [DecidableEq C]

/-- Instantiate the two graph templates at every index, with precisely the
same designated flexible vertices in their shared first part. -/
theorem template_family_graphs (s : Finset ι) (A B D FA FB FD : ι→Finset P) (m : ℕ)
    (hT : ∀ A B FA FB : Finset P, A.card=7*m → B.card=7*m → FA⊆A → FB⊆B →
      FA.card=2*m → FB.card=2*m → ∃ E, RobustBipartiteTemplate A B FA FB m E)
    (hA : ∀ i∈s,(A i).card=7*m) (hB : ∀ i∈s,(B i).card=7*m) (hD : ∀ i∈s,(D i).card=7*m)
    (hFA : ∀ i∈s,FA i⊆A i) (hFB : ∀ i∈s,FB i⊆B i) (hFD : ∀ i∈s,FD i⊆D i)
    (hFAC : ∀ i∈s,(FA i).card=2*m) (hFBC : ∀ i∈s,(FB i).card=2*m)
    (hFDC : ∀ i∈s,(FD i).card=2*m) :
    ∃ E F : ι→Finset (P×P),
      (∀ i∈s,RobustBipartiteTemplate (A i) (B i) (FA i) (FB i) m (E i)) ∧
      (∀ i∈s,RobustBipartiteTemplate (A i) (D i) (FA i) (FD i) m (F i)) := by
  classical
  have hE (i:ι) : ∃ T : Finset (P×P), i∈s → RobustBipartiteTemplate (A i) (B i) (FA i) (FB i) m T := by
    by_cases hi : i∈s
    · obtain ⟨T,h⟩ := hT _ _ _ _ (hA i hi) (hB i hi) (hFA i hi) (hFB i hi) (hFAC i hi) (hFBC i hi)
      exact ⟨T,fun _ => h⟩
    · exact ⟨∅,fun h => False.elim (hi h)⟩
  have hF (i:ι) : ∃ T : Finset (P×P), i∈s → RobustBipartiteTemplate (A i) (D i) (FA i) (FD i) m T := by
    by_cases hi : i∈s
    · obtain ⟨T,h⟩ := hT _ _ _ _ (hA i hi) (hD i hi) (hFA i hi) (hFD i hi) (hFAC i hi) (hFDC i hi)
      exact ⟨T,fun _ => h⟩
    · exact ⟨∅,fun h => False.elim (hi h)⟩
  choose E hE using hE
  choose F hF using hF
  exact ⟨E,F,hE,hF⟩

variable [Add G]

/-- Once every template edge has its own local absorber, the selected
balanced deletions are enough to absorb the external piece. The remaining
pair matchings, their union, and all exact endpoint coverage are derived,
not extra assumptions. -/
theorem template_family_complete_absorber (I : DenseInstance G C) (s : Finset ι)
    (A B D FA FB FD X Y Z : ι→Finset P) (E F : ι→Finset (P×P)) (m : ℕ)
    (pair : P→AbsPiece G C) (R : Edge P P→AbsPiece G C) (S : AbsPiece G C)
    (hparts : TemplatePartDisjoint s A B D)
    (hE : ∀ i∈s,RobustBipartiteTemplate (A i) (B i) (FA i) (FB i) m (E i))
    (hF : ∀ i∈s,RobustBipartiteTemplate (A i) (D i) (FA i) (FD i) m (F i))
    (hFA : ∀ i∈s,FA i⊆A i) (hFB : ∀ i∈s,FB i⊆B i) (hFD : ∀ i∈s,FD i⊆D i)
    (hx : ∀ i∈s,X i⊆FA i) (hy : ∀ i∈s,Y i⊆FB i) (hz : ∀ i∈s,Z i⊆FD i)
    (hxy : ∀ i∈s,(X i).card=(Y i).card) (hxz : ∀ i∈s,(X i).card=(Z i).card)
    (hm : ∀ i∈s,(X i).card≤m)
    (hPP : ∀ a∈(s.biUnion A∪s.biUnion B∪s.biUnion D),
      ∀ b∈(s.biUnion A∪s.biUnion B∪s.biUnion D),a≠b→(pair a).disj (pair b))
    (hRR : ∀ e∈templateFamilyEdges s A B D E F,∀ f∈templateFamilyEdges s A B D E F,
      e≠f→(R e).disj (R f))
    (hRP : ∀ e∈templateFamilyEdges s A B D E F,∀ p∈(s.biUnion A∪s.biUnion B∪s.biUnion D),
      (R e).disj (pair p))
    (hAbs : ∀ e∈templateFamilyEdges s A B D E F, AbsorbsPiece I (R e) (pieceUnion (templateEdgePairs e) pair))
    (hU : AbsorbsPiece I (pieceUnion (s.biUnion X∪s.biUnion Y∪s.biUnion Z) pair) S)
    (hS : ((pieceUnion (templateFamilyEdges s A B D E F) R).cup
      (pieceUnion (s.biUnion A∪s.biUnion B∪s.biUnion D) pair)).disj S) :
    AbsorbsPiece I ((pieceUnion (templateFamilyEdges s A B D E F) R).cup
      (pieceUnion (s.biUnion A∪s.biUnion B∪s.biUnion D) pair)) S := by
  obtain ⟨M,hM,_,hc,hd⟩ := templateFamily_remaining_matching s A B D FA FB FD X Y Z E F m
    hparts hE hF hFA hFB hFD hx hy hz hxy hxz hm
  have hx' : s.biUnion X⊆s.biUnion A := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,hi,hFA i hi (hx i hi hp)⟩
  have hy' : s.biUnion Y⊆s.biUnion B := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,hi,hFB i hi (hy i hi hp)⟩
  have hz' : s.biUnion Z⊆s.biUnion D := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,hi,hFD i hi (hz i hi hp)⟩
  exact template_complete_absorber I _ _ _ M pair R S (union_subset_union (union_subset_union hx' hy') hz')
    hM hc hd hPP hRR hRP hAbs hU hS

end DenseCyclicSums
