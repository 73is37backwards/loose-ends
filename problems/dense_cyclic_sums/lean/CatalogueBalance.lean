module
public import problems.dense_cyclic_sums.lean.SourceMarkedCatalogue
public import problems.dense_cyclic_sums.lean.BalancedMarkedUnion

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq K]

/-- The selected enlarged local set is bounded by the fixed catalogue size:
this is the actual tagged support used by the two-phase greedy selection. -/
theorem SourceMarkedCatalogue.support_card {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (C : SourceMarkedCatalogue X Y Z param ε β D q N)
    (hN : 54≤N) {f : SourceForm X Y Z} {i : Fin q} (hi : i∈C.s f) :
    (C.A f i).vertices.card≤2*N :=
  ((C.good f i hi).1.2.2.2.2.1).trans (Nat.mul_le_mul_left 2 ((C.raw.occupied_card f i).trans hN))

omit [DecidableEq K] in
/-- From any pairwise-disjoint selection of successful local forms, construct
exactly the oriented retained subfamilies required in the template. The three
classes have equal cardinalities at each index, and their endpoint union is
exactly the enlarged support of those selected local witnesses. -/
theorem SourceMarkedCatalogue.balanced_selection {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (C : SourceMarkedCatalogue X Y Z param ε β D q N)
    (s : Finset K) (f : K→SourceForm X Y Z) (j : K→Fin q)
    (hgood : ∀ k∈s,j k∈C.s (f k))
    (hdisj : ∀ k∈s,∀ l∈s,k≠l→Disjoint (C.A (f k) (j k)).vertices (C.A (f l) (j l)).vertices) :
    ∃ B : Fin ell→Fin 3→Finset (PartnerVertex G×PartnerVertex G),
      (∀ i a, B i a ⊆ retainedPairs C.ω i (signedPartnerPairs X Y Z (param i).1 (param i).2 a)) ∧
      (∀ i a b,(B i a).card=(B i b).card) ∧
      ((Finset.univ : Finset (Fin ell)).biUnion (fun i => (Finset.univ : Finset (Fin 3)).biUnion
        (fun a => pairEndVertices (B i a))))=s.biUnion (fun k => (C.A (f k) (j k)).vertices) := by
  classical
  let M := fun k => C.raw.matching (f k) (j k)
  let idx := fun k => C.idx (f k) (j k)
  let A := fun k => C.A (f k) (j k)
  have he (k : K) (hk : k∈s) := (C.good (f k) (j k) (hgood k hk)).1
  have hm (k : K) := C.raw.matching_perfect (f k) (j k)
  have hOrig (k : K) (_hk : k∈s) (e : CoreEdge G) (h : e∈M k) : CoreValid X Y Z ∅ e := by
    obtain ⟨hx,hy,hz,hch,_⟩ := (hm k).2.2 e h
    exact ⟨hx,hy,hz,hch,by simp⟩
  have hPart (k : K) (hk : k∈s) (e : CoreEdge G) (h : e∈M k) :
      CoreValid X Y Z ∅ (signedPartnerEdge (param (idx k e)).1 (param (idx k e)).2 e) :=
    partnerGoodIndices_valid ((he k hk).1 e h)
  have hMark (k : K) (hk : k∈s) (e : CoreEdge G) (h : e∈M k) (v : PartnerVertex G) (hv : v∈signedEdgeVerts e) :
      v∈(A k).vertices ∧ partnerPerm (param (idx k e)).1 (param (idx k e)).2 v∈(A k).vertices ∧
      (A k).mark v=(idx k e,true) ∧ (A k).mark (partnerPerm (param (idx k e)).1 (param (idx k e)).2 v)=(idx k e,false) :=
    (he k hk).2.2.2.2.2 e h v hv
  have hcover (k : K) (hk : k∈s) : (A k).vertices=(M k).biUnion signedEdgeVerts ∪
      partnerImageUnion (fun i => partnerPerm (param i).1 (param i).2) signedEdgeVerts (M k) (idx k) := by
    have H := (he k hk).2.2.2.1
    rw [←(hm k).2.1,←signedEdgeVerts_union] at H
    exact H
  refine ⟨assignedPairs param s M idx,?_,?_,?_⟩
  · intro i a
    apply assignedPairs_subset_retained X Y Z param s M idx A C.ω
      (fun k hk=>(C.good (f k) (j k) (hgood k hk)).2) hOrig hPart hMark
  · intro i a b
    exact assignedPairs_balanced param s M idx A (fun k _=>(hm k).1)
      (fun k hk e h v hv=>(hMark k hk e h v hv).1) hdisj i a b
  · exact assignedPairs_cover param s M idx A hcover

end DenseCyclicSums
