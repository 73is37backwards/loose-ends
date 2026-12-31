module
public import problems.dense_cyclic_sums.lean.PartnerMaps

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- The inverse conversion from tagged sets to actual signed core pieces. -/
def signedVertsPiece (B : Finset (PartnerVertex G)) : AbsPiece G G :=
  ⟨(B.filter (fun v=>v.1=0)).image Prod.snd,
    (B.filter (fun v=>v.1=1)).image Prod.snd,
    (B.filter (fun v=>v.1=2)).image Prod.snd⟩

omit [Fintype G] [AddCommGroup G] in
theorem signedVertsPiece_inverse (B : Finset (PartnerVertex G)) :
    signedPieceVerts (signedVertsPiece B)=B := by
  ext v
  obtain ⟨j,a⟩ := v
  fin_cases j <;> simp [mem_signedPieceVerts,signedVertsPiece]

/-- The bad edges incident to a signed core vertex. -/
def partnerDegree (F : Finset (CoreEdge G)) (v : PartnerVertex G) : ℕ :=
  (F.filter (fun e => v∈signedEdgeVerts e)).card

omit [Fintype G] [AddCommGroup G] in
theorem partnerDegree_zero (F : Finset (CoreEdge G)) (x : G) :
    partnerDegree F (0,x)=(F.filter (fun e => e.1=x)).card := by
  simp [partnerDegree,signedEdgeVerts,Prod.ext_iff,eq_comm]

omit [Fintype G] [AddCommGroup G] in
theorem partnerDegree_one (F : Finset (CoreEdge G)) (x : G) :
    partnerDegree F (1,x)=(F.filter (fun e => e.2.1=x)).card := by
  simp [partnerDegree,signedEdgeVerts,Prod.ext_iff,eq_comm]

omit [Fintype G] [AddCommGroup G] in
theorem partnerDegree_two (F : Finset (CoreEdge G)) (x : G) :
    partnerDegree F (2,x)=(F.filter (fun e => e.2.2=x)).card := by
  simp [partnerDegree,signedEdgeVerts,Prod.ext_iff,eq_comm]

omit [AddCommGroup G] in
theorem partnerDegree_sum (F : Finset (CoreEdge G)) :
    ∑ v : PartnerVertex G, partnerDegree F v=3*F.card := by
  have h (v : PartnerVertex G) : partnerDegree F v = ∑ e∈F, (if v∈signedEdgeVerts e then 1 else 0 : ℕ) := by
    rw [←Finset.sum_filter]
    simp [partnerDegree]
  simp_rw [h]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e∈F,(3:ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [←Finset.sum_filter]
      have h' : (univ:Finset (PartnerVertex G)).filter (fun v=>v∈signedEdgeVerts e)=signedEdgeVerts e := by
        ext v; simp
      rw [h']
      simp [signedEdgeVerts_card]
    _ = _ := by simp [Nat.mul_comm]

def badPartnerVertices (F : Finset (CoreEdge G)) (D : ℕ) :
    Finset (PartnerVertex G) := univ.filter (fun v => D<partnerDegree F v)

def restrictedBadEdges (F : Finset (CoreEdge G)) (D : ℕ) :
    Finset (CoreEdge G) := F.filter (fun e => Disjoint (signedEdgeVerts e) (badPartnerVertices F D))

omit [AddCommGroup G] in
/-- The high bad-degree vertices consume at least D+1 incidences each. -/
theorem badPartnerVertices_bound (F : Finset (CoreEdge G)) (D : ℕ) :
    (D+1)*(badPartnerVertices F D).card≤3*F.card := by
  calc
    _ = ∑ v∈badPartnerVertices F D,(D+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ v∈badPartnerVertices F D,partnerDegree F v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : PartnerVertex G, partnerDegree F v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := partnerDegree_sum F

omit [AddCommGroup G] in
/-- After removing edges incident to the high bad-degree vertices, every
vertex has degree bounded by D. -/
theorem restrictedBad_degree (F : Finset (CoreEdge G)) (D : ℕ) (v : PartnerVertex G) :
    partnerDegree (restrictedBadEdges F D) v≤D := by
  by_cases hv : v∈badPartnerVertices F D
  · have h : ((restrictedBadEdges F D).filter (fun e=>v∈signedEdgeVerts e))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,hve⟩ := Finset.mem_filter.mp he
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hve hv
    simp [partnerDegree,h]
  · have h1 : partnerDegree F v≤D := by simpa [badPartnerVertices] using hv
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans h1

/-- The actual local matching constructed outside B0 and F' uses only good
core edges, as required in the next source step. -/
theorem corePerfect_partnerGood {X Y Z : Finset G} {ell : ℕ} (param : Fin ell→G×G)
    (ε : ℝ) (D : ℕ) (P : AbsPiece G G) (M : Finset (CoreEdge G))
    (hM : CorePerfect X Y Z (restrictedBadEdges (partnerBadEdges X Y Z param ε) D) P M)
    (hP : Disjoint (signedPieceVerts P)
      (badPartnerVertices (partnerBadEdges X Y Z param ε) D)) :
    ∀ e∈M, PartnerGood X Y Z param ε e := by
  classical
  intro e he
  by_contra hb
  have H := hM.2.2 e he
  have hv : e ∈ allSignedEdges X Y Z := mem_allSignedEdges.mpr
    ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,by simp⟩
  have hf : e∈partnerBadEdges X Y Z param ε := Finset.mem_filter.mpr ⟨hv,hb⟩
  have hsub : signedEdgeVerts e⊆signedPieceVerts P := by
    rw [←hM.2.1,←signedEdgeVerts_union]
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨e,he,hv⟩
  exact H.2.2.2.2 (Finset.mem_filter.mpr ⟨hf,Finset.disjoint_of_subset_left hsub hP⟩)

end DenseCyclicSums
