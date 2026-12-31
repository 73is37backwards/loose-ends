module
public import problems.dense_cyclic_sums.lean.SignedTemplateAdapter

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {G C K : Type*} [DecidableEq G] [DecidableEq C] [DecidableEq K] [AddCommGroup G]

omit [DecidableEq K] in
/-- The selected assigned pair identifiers have exactly the actual enlarged
vertex set after transport to occurrence vertices. No extra actual-piece
coverage premise is required in the template completion. -/
lemma signedTemplate_selectedAssigned_cover {ell : ℕ} (param : Fin ell→G×G)
    (s : Finset K) (M : K→Finset (CoreEdge G)) (idx : K→CoreEdge G→Fin ell)
    (A : K→LocalMark (PartnerVertex G) (Fin ell)) (f : G→C)
    (hA : ∀ k∈s, (A k).vertices=(M k).biUnion signedEdgeVerts ∪
      partnerImageUnion (fun i => partnerPerm (param i).1 (param i).2) signedEdgeVerts (M k) (idx k)) :
    tagPiece (pieceUnion (signedTemplateAll (fun ij => assignedPairs param s M idx ij.1 ij.2))
      (signedTemplatePair f)) = (s.biUnion (fun k => (A k).vertices)).image (liftPartnerVertex f) := by
  rw [signedTemplate_tag_occupied,signedTemplate_occupied_nested,assignedPairs_cover param s M idx A hA]

omit [AddCommGroup G] in
/-- Actual selected pieces are determined by their tagged vertex set. -/
lemma signedTemplate_tag_inj {P Q : AbsPiece G C} (h : tagPiece P=tagPiece Q) : P=Q := by
  have h₁ := tagPiece_sub.mp h.le
  have h₂ := tagPiece_sub.mp h.ge
  exact absPiece_ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2.1 h₂.2.1) (le_antisymm h₁.2.2 h₂.2.2)

/-- Final specialization of generic template completion to signed pair
families. The deleted families are contained in the designated flexible
subsets, and have equal bounded size at each index. -/
lemma signedTemplate_complete_absorber (I : DenseInstance G C) (f : G→C)
    {ell : ℕ} (Q flex D : (Fin ell×Fin 3)→Finset (SignedPairId G))
    (E F : Fin ell→Finset (SignedPairId G×SignedPairId G)) (m : ℕ)
    (R : Edge (SignedPairId G) (SignedPairId G)→AbsPiece G C) (S : AbsPiece G C)
    (hparts : PairFamilyDisjoint Q)
    (hE : ∀ i,RobustBipartiteTemplate (Q (i,0)) (Q (i,1)) (flex (i,0)) (flex (i,1)) m (E i))
    (hF : ∀ i,RobustBipartiteTemplate (Q (i,0)) (Q (i,2)) (flex (i,0)) (flex (i,2)) m (F i))
    (hflex : ∀ ij, flex ij⊆Q ij) (hD : ∀ ij,D ij⊆flex ij)
    (hDx : ∀ i,(D (i,0)).card=(D (i,1)).card) (hDy : ∀ i,(D (i,0)).card=(D (i,2)).card)
    (hDm : ∀ i,(D (i,0)).card≤m)
    (hPP : ∀ a∈signedTemplateAll Q,∀ b∈signedTemplateAll Q,a≠b→(signedTemplatePair f a).disj (signedTemplatePair f b))
    (hRR : ∀ e∈templateFamilyEdges univ (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2)) E F,
      ∀ e'∈templateFamilyEdges univ (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2)) E F,
        e≠e'→(R e).disj (R e'))
    (hRP : ∀ e∈templateFamilyEdges univ (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2)) E F,
      ∀ p∈signedTemplateAll Q,(R e).disj (signedTemplatePair f p))
    (hAbs : ∀ e∈templateFamilyEdges univ (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2)) E F,
      AbsorbsPiece I (R e) (pieceUnion (templateEdgePairs e) (signedTemplatePair f)))
    (hU : AbsorbsPiece I (pieceUnion (signedTemplateAll D) (signedTemplatePair f)) S)
    (hS : ((pieceUnion (templateFamilyEdges univ (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2)) E F) R).cup
      (pieceUnion (signedTemplateAll Q) (signedTemplatePair f))).disj S) :
    AbsorbsPiece I ((pieceUnion (templateFamilyEdges univ (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2)) E F) R).cup
      (pieceUnion (signedTemplateAll Q) (signedTemplatePair f))) S := by
  exact template_family_complete_absorber I univ (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2))
    (fun i=>flex (i,0)) (fun i=>flex (i,1)) (fun i=>flex (i,2))
    (fun i=>D (i,0)) (fun i=>D (i,1)) (fun i=>D (i,2)) E F m (signedTemplatePair f) R S
    (signedTemplate_partDisjoint hparts) (fun i _=>hE i) (fun i _=>hF i)
    (fun i _=>hflex (i,0)) (fun i _=>hflex (i,1)) (fun i _=>hflex (i,2))
    (fun i _=>hD (i,0)) (fun i _=>hD (i,1)) (fun i _=>hD (i,2))
    (fun i _=>hDx i) (fun i _=>hDy i) (fun i _=>hDm i) hPP hRR hRP hAbs hU hS

end DenseCyclicSums
