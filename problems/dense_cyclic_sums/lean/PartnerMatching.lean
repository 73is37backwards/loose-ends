module
public import problems.dense_cyclic_sums.lean.SignedPartnerEnlargement
public import problems.dense_cyclic_sums.lean.ReplacementGlue

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable {ell : ℕ}

def chosenPartnerMatching (param : Fin ell→G×G) (M : Finset (CoreEdge G)) (idx : CoreEdge G→Fin ell) :
    Finset (CoreEdge G) :=
  M.image (fun e => signedPartnerEdge (param (idx e)).1 (param (idx e)).2 e)

omit [Fintype G] in
theorem chosenPartnerMatching_verts (param : Fin ell→G×G) (M : Finset (CoreEdge G)) (idx : CoreEdge G→Fin ell) :
    (chosenPartnerMatching param M idx).biUnion signedEdgeVerts =
      partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx := by
  ext v
  constructor
  · intro hv
    obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨f,hf,by simpa [indexedPartnerPerm,signedPartnerEdge_verts] using hv⟩
  · intro hv
    obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨e,he,rfl⟩,
      by simpa [indexedPartnerPerm,signedPartnerEdge_verts] using hv⟩

omit [Fintype G] in
/-- All partner edges form a matching of the original core, not necessarily
of the restricted core: good edges may have bad partners. This is intentional,
since only the base helper matching has to avoid the forbidden bad edges. -/
theorem chosenPartnerMatching_perfect {X Y Z : Finset G} {param : Fin ell→G×G} {ε : ℝ}
    {M : Finset (CoreEdge G)} {R S : Finset (PartnerVertex G)}
    {idx : CoreEdge G→Fin ell} {A : LocalMark (PartnerVertex G) (Fin ell)}
    (hE : PartnerEnlarged (indexedPartnerPerm param) signedEdgeVerts M R S
      (partnerGoodIndices X Y Z param ε) idx A) :
    CorePerfect X Y Z ∅ (signedVertsPiece
      (partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx))
      (chosenPartnerMatching param M idx) := by
  let f (e:CoreEdge G) := signedPartnerEdge (param (idx e)).1 (param (idx e)).2 e
  have hd : ∀ a∈M,∀ b∈M,a≠b→Disjoint (signedEdgeVerts (f a)) (signedEdgeVerts (f b)) := by
    intro a ha b hb hne
    simpa [f,indexedPartnerPerm,signedPartnerEdge_verts] using hE.2.1 a ha b hb hne
  have hm : IsMatching (chosenPartnerMatching param M idx) := by
    have hgen (j:Fin 3) (pv:CoreEdge G→G)
        (hp:∀ e,(j,pv e)∈signedEdgeVerts e) :
        ∀ a∈M.image f,∀ b∈M.image f,pv a=pv b→a=b := by
      intro a ha b hb he
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      by_cases hh : a'=b'
      · rw [hh]
      · exact False.elim (Finset.disjoint_left.mp (hd a' ha' b' hb' hh)
          (hp (f a')) (he.symm ▸ hp (f b')))
    exact ⟨hgen 0 Prod.fst (fun e=>by simp [signedEdgeVerts]),
      hgen 1 (fun e=>e.2.1) (fun e=>by simp [signedEdgeVerts]),
      hgen 2 (fun e=>e.2.2) (fun e=>by simp [signedEdgeVerts])⟩
  refine ⟨hm,?_,?_⟩
  · have H : signedPieceVerts (edgePiece (chosenPartnerMatching param M idx)) =
      signedPieceVerts (signedVertsPiece (partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx)) := by
      rw [←signedEdgeVerts_union,chosenPartnerMatching_verts,signedVertsPiece_inverse]
    apply absPiece_ext
    · ext a
      have hh := congrArg (fun B : Finset (PartnerVertex G) => (0,a)∈B) H
      simpa [mem_signedPieceVerts] using Iff.of_eq hh
    · ext a
      have hh := congrArg (fun B : Finset (PartnerVertex G) => (1,a)∈B) H
      simpa [mem_signedPieceVerts] using Iff.of_eq hh
    · ext a
      have hh := congrArg (fun B : Finset (PartnerVertex G) => (2,a)∈B) H
      simpa [mem_signedPieceVerts] using Iff.of_eq hh
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact partnerGoodIndices_valid (hE.1 a ha)

end DenseCyclicSums
