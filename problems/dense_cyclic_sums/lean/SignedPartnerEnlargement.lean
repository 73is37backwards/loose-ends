module
public import problems.dense_cyclic_sums.lean.PartnerFamilies
public import problems.dense_cyclic_sums.lean.PartnerBad

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable {ell : ℕ}

def indexedPartnerPerm (param : Fin ell→G×G) (i : Fin ell) : PartnerVertex G ≃ PartnerVertex G :=
  partnerPerm (param i).1 (param i).2

def partnerGoodIndices (X Y Z : Finset G) (param : Fin ell→G×G)
    (ε : ℝ) (e : CoreEdge G) : Finset (Fin ell) := by
  classical
  exact if h : PartnerGood X Y Z param ε e then Classical.choose h else ∅

omit [Fintype G] in
theorem partnerGoodIndices_spec {X Y Z : Finset G} {param : Fin ell→G×G}
    {ε : ℝ} {e : CoreEdge G} (h : PartnerGood X Y Z param ε e) :
    ε*(ell:ℝ)/4≤(partnerGoodIndices X Y Z param ε e).card ∧
    (∀ i∈partnerGoodIndices X Y Z param ε e,
      CoreValid X Y Z ∅ (signedPartnerEdge (param i).1 (param i).2 e) ∧
      Disjoint (signedEdgeVerts e) (signedEdgeVerts (signedPartnerEdge (param i).1 (param i).2 e))) ∧
    ∀ i∈partnerGoodIndices X Y Z param ε e,
      ∀ j∈partnerGoodIndices X Y Z param ε e,i≠j→
      Disjoint (signedEdgeVerts (signedPartnerEdge (param i).1 (param i).2 e))
        (signedEdgeVerts (signedPartnerEdge (param j).1 (param j).2 e)) := by
  classical
  simp only [partnerGoodIndices,dite_eq_left h]
  exact Classical.choose_spec h

omit [Fintype G] in
theorem partnerGoodIndices_valid {X Y Z : Finset G} {param : Fin ell→G×G}
    {ε : ℝ} {e : CoreEdge G} {i : Fin ell}
    (hi : i∈partnerGoodIndices X Y Z param ε e) :
    CoreValid X Y Z ∅ (signedPartnerEdge (param i).1 (param i).2 e) := by
  by_cases h : PartnerGood X Y Z param ε e
  · exact ((partnerGoodIndices_spec h).2.1 i hi).1
  · simp [partnerGoodIndices,h] at hi

omit [Fintype G] in
theorem partnerGoodIndices_disjoint {X Y Z : Finset G} {param : Fin ell→G×G}
    {ε : ℝ} {e : CoreEdge G} {i j : Fin ell}
    (hi : i∈partnerGoodIndices X Y Z param ε e)
    (hj : j∈partnerGoodIndices X Y Z param ε e) (hne : i≠j) :
    Disjoint ((signedEdgeVerts e).image (indexedPartnerPerm param i))
      ((signedEdgeVerts e).image (indexedPartnerPerm param j)) := by
  by_cases h : PartnerGood X Y Z param ε e
  · simp only [indexedPartnerPerm,signedPartnerEdge_verts]
    exact (partnerGoodIndices_spec h).2.2 i hi j hj hne
  · simp [partnerGoodIndices,h] at hi

/-- Full signed-core instance of source §7.2 enlargement. Core matchings,
bad-vertex avoidance, candidate sizes and previous disjointness are the
ordinary hypotheses proved by the local-helper construction. -/
theorem signed_many_partner_enlarged {Q : Type*} [DecidableEq Q] [NeZero ell]
    (X Y Z : Finset G) (param : Fin ell→G×G) (ε : ℝ) (D : ℕ)
    (F : Finset Q) (M : Q→Finset (CoreEdge G)) (R S : Q→AbsPiece G G)
    (N B m : ℕ)
    (hM : ∀ q∈F,CorePerfect X Y Z
      (restrictedBadEdges (partnerBadEdges X Y Z param ε) D) (R q) (M q))
    (havoid : ∀ q∈F,Disjoint (signedPieceVerts (R q))
      (badPartnerVertices (partnerBadEdges X Y Z param ε) D))
    (hR : ∀ q∈F,(signedPieceVerts (R q)).card≤N)
    (hS : ∀ q∈F,(signedPieceVerts (S q)).card≤B)
    (hRd : ∀ q∈F,∀ r∈F,q≠r→(R q).disj (R r))
    (hg : 2*(N:ℝ)+B<ε*(ell:ℝ)/4)
    (hbudget : m+(ell+1)*(2*N*m)<F.card) :
    ∃ (s : Finset Q) (idx : Q→CoreEdge G→Fin ell)
      (A : Q→LocalMark (PartnerVertex G) (Fin ell)),
      s⊆F ∧ s.card=m ∧
      (∀ q∈s,PartnerEnlarged (indexedPartnerPerm param) signedEdgeVerts
        (M q) (signedPieceVerts (R q)) (signedPieceVerts (S q))
        (partnerGoodIndices X Y Z param ε) (idx q) (A q)) ∧
      ∀ q∈s,∀ r∈s,q≠r→Disjoint (A q).vertices (A r).vertices := by
  apply many_partner_enlarged (indexedPartnerPerm param) signedEdgeVerts F M
    (fun q => signedPieceVerts (R q)) (fun q=>signedPieceVerts (S q))
    (partnerGoodIndices X Y Z param ε) N m
  · intro q hq
    rw [signedEdgeVerts_union,(hM q hq).2.1]
  · intro q hq e he f hf hne
    exact signedEdgeVerts_disjoint (hM q hq).1 he hf hne
  · exact hR
  · intro q hq r hr hne
    exact (signedPieceVerts_disj _ _).mpr (hRd q hq r hr hne)
  · intro q hq e he
    have hh := corePerfect_partnerGood param ε D (R q) (M q) (hM q hq) (havoid q hq) e he
    have hp := (partnerGoodIndices_spec hh).1
    have h1 : ((signedPieceVerts (R q)).card:ℝ)≤N := by exact_mod_cast hR q hq
    have h2 : ((signedPieceVerts (S q)).card:ℝ)≤B := by exact_mod_cast hS q hq
    have h3 : 2*((signedPieceVerts (R q)).card:ℝ)+(signedPieceVerts (S q)).card <
        (partnerGoodIndices X Y Z param ε e).card := by linarith
    exact_mod_cast h3
  · intro e a ha b hb hne
    exact partnerGoodIndices_disjoint ha hb hne
  · simpa using hbudget

omit [Fintype G] in
/-- Every selected and marked original vertex contributes one actual
retained partner pair at the chosen index and the original vertex's type. -/
theorem retained_of_partner_enlarged {X Y Z : Finset G} {param : Fin ell→G×G} {ε : ℝ}
    {M : Finset (CoreEdge G)} {R S : Finset (PartnerVertex G)}
    {idx : CoreEdge G→Fin ell} {A : LocalMark (PartnerVertex G) (Fin ell)}
    (hE : PartnerEnlarged (indexedPartnerPerm param) signedEdgeVerts M R S
      (partnerGoodIndices X Y Z param ε) idx A)
    (hM : ∀ e∈M,CoreValid X Y Z ∅ e)
    {ω : Marking (PartnerVertex G) (Fin ell)} (hω : goodLocal ω A) :
    ∀ e∈M,∀ v∈signedEdgeVerts e,
      (v,indexedPartnerPerm param (idx e) v) ∈ retainedPairs ω (idx e)
        (signedPartnerPairs X Y Z (param (idx e)).1 (param (idx e)).2 v.1) := by
  intro e he v hv
  obtain ⟨hvA,hpvA,hm,hpm⟩ := hE.2.2.2.2.2 e he v hv
  have ht := partnerGoodIndices_valid (hE.1 e he)
  have heValid := hM e he
  have hvCore : v∈signedPieceVerts ⟨X,Y,Z⟩ := by
    obtain ⟨j,a⟩ := v
    fin_cases j <;> simp [mem_signedPieceVerts,signedEdgeVerts,Prod.ext_iff] at hv ⊢
    · simpa [hv] using heValid.1
    · simpa [hv] using heValid.2.1
    · simpa [hv] using heValid.2.2.1
  have hpv : indexedPartnerPerm param (idx e) v ∈
      signedEdgeVerts (signedPartnerEdge (param (idx e)).1 (param (idx e)).2 e) := by
    rw [←signedPartnerEdge_verts]
    exact Finset.mem_image_of_mem _ hv
  have hpvCore : indexedPartnerPerm param (idx e) v∈signedPieceVerts ⟨X,Y,Z⟩ := by
    let w := indexedPartnerPerm param (idx e) v
    change w∈_ at hpv ⊢
    obtain ⟨j,a⟩ := w
    fin_cases j <;> simp [mem_signedPieceVerts,signedEdgeVerts,Prod.ext_iff] at hpv ⊢
    · simpa [hpv] using ht.1
    · simpa [hpv] using ht.2.1
    · simpa [hpv] using ht.2.2.1
  have hne : indexedPartnerPerm param (idx e) v≠v := by
    intro h
    rw [h,hm] at hpm
    cases hpm
  have hPair : (v,indexedPartnerPerm param (idx e) v) ∈
      signedPartnerPairs X Y Z (param (idx e)).1 (param (idx e)).2 v.1 :=
    mem_signedPartnerPairs.mpr ⟨hvCore,rfl,hpvCore,hne,rfl⟩
  exact retain_of_goodLocal hω hPair hvA hpvA hm hpm

end DenseCyclicSums
