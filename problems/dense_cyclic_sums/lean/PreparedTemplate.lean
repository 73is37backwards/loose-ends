module

public import problems.dense_cyclic_sums.lean.NearFullBudget
public import problems.dense_cyclic_sums.lean.SignedTemplateSelected

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Actual globally disjoint partner families and the two robust bipartite
templates at every index, preserving every originally marked pair. -/
structure PreparedTemplate (X Y Z : Finset G) {ell : ℕ} (param : Fin ell→G×G)
    (ω : Marking (PartnerVertex G) (Fin ell)) (m : ℕ) where
  Q : (Fin ell×Fin 3)→Finset (SignedPairId G)
  flex : (Fin ell×Fin 3)→Finset (SignedPairId G)
  extend : ∀ ij, retainedPairs ω ij.1 (signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2)⊆flex ij ∧
    flex ij⊆Q ij ∧ Q ij⊆signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2 ∧
    (Q ij).card=7*m ∧ (flex ij).card=2*m
  disj : PairFamilyDisjoint Q
  E : Fin ell→Finset (SignedPairId G×SignedPairId G)
  F : Fin ell→Finset (SignedPairId G×SignedPairId G)
  robustE : ∀ i, RobustBipartiteTemplate (Q (i,0)) (Q (i,1)) (flex (i,0)) (flex (i,1)) m (E i)
  robustF : ∀ i, RobustBipartiteTemplate (Q (i,0)) (Q (i,2)) (flex (i,0)) (flex (i,2)) m (F i)

namespace PreparedTemplate
variable {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
  {ω : Marking (PartnerVertex G) (Fin ell)} {m : ℕ}
  (P : PreparedTemplate X Y Z param ω m)

/-- All pair IDs placed in the eventual absorbing triple. -/
def allPairs : Finset (SignedPairId G) := signedTemplateAll P.Q

/-- All template hyperedges; one fixed local absorber is installed per edge. -/
def edges : Finset (Edge (SignedPairId G) (SignedPairId G)) :=
  templateFamilyEdges Finset.univ (fun i : Fin ell => P.Q (i,0)) (fun i : Fin ell => P.Q (i,1))
    (fun i : Fin ell => P.Q (i,2)) P.E P.F

omit [Fintype G] in
lemma allPairs_card : P.allPairs.card≤21*ell*m := by
  have hh := template_pair_ids_card (s:=(Finset.univ : Finset (Fin ell)))
    (fun i=>P.Q (i,0)) (fun i=>P.Q (i,1)) (fun i=>P.Q (i,2)) m
    (fun i _ => (P.extend (i,0)).2.2.2.1.le) (fun i _ => (P.extend (i,1)).2.2.2.1.le)
    (fun i _ => (P.extend (i,2)).2.2.2.1.le)
  simpa only [allPairs,signedTemplateAll,Finset.card_univ,Fintype.card_fin] using hh

omit [Fintype G] in
lemma edges_card : P.edges.card≤ell*(7*m*256^2) := by
  have hh := templateFamilyEdges_card (s:=(Finset.univ : Finset (Fin ell)))
    (fun i=>P.Q (i,0)) (fun i=>P.Q (i,1)) (fun i=>P.Q (i,2))
    (fun i=>P.flex (i,0)) (fun i=>P.flex (i,1)) (fun i=>P.flex (i,2)) P.E P.F m
    (fun i _=>P.robustE i) (fun i _=>P.robustF i) (fun i _=>(P.extend (i,0)).2.2.2.1)
  simpa only [edges,Finset.card_univ,Fintype.card_fin] using hh

omit [Fintype G] in
lemma validPairs (ij : Fin ell×Fin 3) : P.Q ij⊆signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2 :=
  (P.extend ij).2.2.1

omit [Fintype G] in
lemma retained_flexible (ij : Fin ell×Fin 3) :
    retainedPairs ω ij.1 (signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2)⊆P.flex ij :=
  (P.extend ij).1

omit [Fintype G] in
lemma parts_disjoint : TemplatePartDisjoint univ (fun i:Fin ell=>P.Q (i,0))
    (fun i:Fin ell=>P.Q (i,1)) (fun i:Fin ell=>P.Q (i,2)) := signedTemplate_partDisjoint P.disj

variable {C : Type*} [DecidableEq C]

omit [Fintype G] in
lemma prebuild_budget (f : G→C) (N B : ℕ)
    (hB : 42*ell*m+70*N*ell*m*256^2≤B) :
    templateVertexCount (pieceUnion P.allPairs (signedTemplatePair f)) + P.edges.card*(10*N)≤B := by
  have hpair := templateVertexCount_union_bound P.allPairs (signedTemplatePair f) 2
    (fun a _ => signedTemplatePair_size f a)
  have he := Nat.mul_le_mul_right (10*N) P.edges_card
  have hp := Nat.mul_le_mul_right 2 P.allPairs_card
  nlinarith

end PreparedTemplate

/-- Instantiate the actual pair extension and graph templates, with all
parameters set by the uniform numerical pack. -/
theorem prepare_template_from_budget {ε α : ℝ} {ellMin mMin : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T (Fintype.card G) mMin)
    {X Y Z : Finset G} (P : SourcePartnerData X Y Z T.ell ε)
    (ω : Marking (PartnerVertex G) (Fin T.ell))
    (hret : ∀ i j, ((retainedPairs ω i (signedPartnerPairs X Y Z (P.param i).1 (P.param i).2 j)).card:ℝ)≤T.β*(Fintype.card G:ℝ))
    (hTemplate : ∀ A B FA FB : Finset (SignedPairId G),
      A.card=7*U.m → B.card=7*U.m → FA⊆A → FB⊆B → FA.card=2*U.m → FB.card=2*U.m →
      ∃ E, RobustBipartiteTemplate A B FA FB U.m E) :
    Nonempty (PreparedTemplate X Y Z P.param ω U.m) := by
  classical
  have hroom (i : Fin T.ell) (j : Fin 3) : 84*T.ell*U.m<(signedPartnerPairs X Y Z (P.param i).1 (P.param i).2 j).card := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    exact U.m_extend.trans_le (P.pairCount i j)
  have hret' (i : Fin T.ell) (j : Fin 3) : (retainedPairs ω i (signedPartnerPairs X Y Z (P.param i).1 (P.param i).2 j)).card≤U.m := by
    exact_mod_cast (hret i j).trans U.m_lo
  obtain ⟨Q,flex,hQ,hdisj⟩ := signed_extend_retained X Y Z P.param ω U.m hroom hret'
  obtain ⟨E,F,hE,hF⟩ := template_family_graphs (s:=(Finset.univ : Finset (Fin T.ell)))
    (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2))
    (fun i=>flex (i,0)) (fun i=>flex (i,1)) (fun i=>flex (i,2)) U.m hTemplate
    (fun i _=>(hQ (i,0)).2.2.2.1) (fun i _=>(hQ (i,1)).2.2.2.1) (fun i _=>(hQ (i,2)).2.2.2.1)
    (fun i _=>(hQ (i,0)).2.1) (fun i _=>(hQ (i,1)).2.1) (fun i _=>(hQ (i,2)).2.1)
    (fun i _=>(hQ (i,0)).2.2.2.2) (fun i _=>(hQ (i,1)).2.2.2.2) (fun i _=>(hQ (i,2)).2.2.2.2)
  exact ⟨⟨Q,flex,hQ,hdisj,E,F,(fun i=>hE i (mem_univ i)),(fun i=>hF i (mem_univ i))⟩⟩

end DenseCyclicSums
