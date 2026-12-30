module
public import problems.dense_cyclic_sums.lean.SourceCatalogue
public import problems.dense_cyclic_sums.lean.PartnerBadBudget

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The selected concrete catalogue, preserving both local matching states,
all retained marked pairs, and the certified enlargement of every good choice. -/
structure SourceMarkedCatalogue (X Y Z : Finset G) {ell : ℕ} (param : Fin ell→G×G)
    (ε β : ℝ) (D q N : ℕ) where
  raw : RawSourceCatalogue X Y Z (restrictedBadEdges (partnerBadEdges X Y Z param ε) D) q
  ω : Marking (PartnerVertex G) (Fin ell)
  s : SourceForm X Y Z→Finset (Fin q)
  idx : SourceForm X Y Z→Fin q→CoreEdge G→Fin ell
  A : SourceForm X Y Z→Fin q→LocalMark (PartnerVertex G) (Fin ell)
  retained : ∀ i j, ((retainedPairs ω i (signedPartnerPairs X Y Z (param i).1 (param i).2 j)).card:ℝ)≤β*(Fintype.card G:ℝ)
  many : ∀ f, β^(2*N+1)*(Fintype.card G:ℝ)/2≤((s f).card:ℝ)
  good : ∀ f i, i∈s f→PartnerEnlarged (indexedPartnerPerm param) signedEdgeVerts
    (raw.matching f i) (signedPieceVerts (raw.occupied f i)) (signedPieceVerts (raw.avoid f i))
    (partnerGoodIndices X Y Z param ε) (idx f i) (A f i) ∧ goodLocal ω (A f i)
  disj : ∀ f i, i∈s f→∀ j, j∈s f→i≠j→Disjoint (A f i).vertices (A f j).vertices

/-- All signed active and base forms now enter the same simultaneous random
marking. The only hypotheses here are quantitative numerical room, actual core
density, and actual exceptional-degree estimates. -/
theorem exists_source_marked_catalogue {ell : ℕ} [NeZero ell]
    (X Y Z : Finset G) (param : Fin ell→G×G) {ε β : ℝ} (D L q m N : ℕ)
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (hcore : NearfullCoreCards ε X Y Z) (hDsmall : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hB : PieceSizeLE (signedVertsPiece (badPartnerVertices (partnerBadEdges X Y Z param ε) D)) L)
    (hL : (L:ℝ)+18*q+16≤ε*(Fintype.card G:ℝ)/100)
    (hβ : 0<β) (hβ1 : β≤1) (hmass : 2*(ell:ℝ)*β≤1)
    (hm : β*(Fintype.card G:ℝ)≤m) (hN : 54≤N)
    (hg : 2*(N:ℝ)+9<ε*(ell:ℝ)/4) (hroom : m+(ell+1)*(2*N*m)<q)
    (hbudget : (ell:ℝ)*3*β+128*(Fintype.card G:ℝ)^10*Real.exp (-(β^(2*N+1)*(Fintype.card G:ℝ))/8)<1) :
    Nonempty (SourceMarkedCatalogue X Y Z param ε β D q N) := by
  classical
  let E := partnerBadEdges X Y Z param ε
  let B0 := badPartnerVertices E D
  let F := restrictedBadEdges E D
  have hD : CoreDegreeBound F D := by
    refine ⟨?_,?_,?_⟩
    · intro x
      exact (partnerDegree_zero F x) ▸ restrictedBad_degree E D (0,x)
    · intro y
      exact (partnerDegree_one F y) ▸ restrictedBad_degree E D (1,y)
    · intro z
      exact (partnerDegree_two F z) ▸ restrictedBad_degree E D (2,z)
  obtain ⟨raw,hrawB,hrawDisj⟩ := exists_raw_catalogue (F:=F) (signedVertsPiece B0) D L q
    hε hεsmall hn hcore hD hDsmall hB hL
  have hav (f : SourceForm X Y Z) (i : Fin q) :
      Disjoint (signedPieceVerts (raw.occupied f i)) B0 := by
    rw [←signedVertsPiece_inverse B0]
    exact (signedPieceVerts_disj _ _).mpr (hrawB f i)
  have hnum : (Fintype.card (SourceForm X Y Z):ℝ)≤128*(Fintype.card G:ℝ)^10 := by
    exact_mod_cast (sourceForm_card (X:=X) (Y:=Y) (Z:=Z))
  have hbud : (ell:ℝ)*3*β+(Fintype.card (SourceForm X Y Z):ℝ)*Real.exp (-(β^(2*N+1)*(Fintype.card G:ℝ))/8)<1 :=
    by
      apply lt_of_le_of_lt _ hbudget
      gcongr
  obtain ⟨ω,s,idx,A,hret,hmany,hgood,hdisj⟩ := signed_prepare_catalogue X Y Z param ε β D hβ hβ1 hmass
    Fintype.card_pos (fun _ : SourceForm X Y Z => Finset.univ) raw.matching raw.occupied raw.avoid N 9 m hm
    (fun f i _=>raw.matching_perfect f i) (fun f i _=>hav f i)
    (fun f i _=>(raw.occupied_card f i).trans hN) (fun f i _=>raw.avoid_card f i)
    (fun f i _ j _ hne=>hrawDisj f i j hne) hg (by intro f; simpa) hbud
  exact ⟨⟨raw,ω,s,idx,A,hret,fun f=>(hmany f).2,hgood,hdisj⟩⟩

end DenseCyclicSums
