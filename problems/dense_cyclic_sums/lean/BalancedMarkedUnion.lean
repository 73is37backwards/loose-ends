module
public import problems.dense_cyclic_sums.lean.PartnerEnlargement

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [DecidableEq K]

/-- The vertex of a signed edge of each of the three types. -/
def signedEdgeVertex (e : CoreEdge G) (j : Fin 3) : PartnerVertex G :=
  if j=0 then (0,e.1) else if j=1 then (1,e.2.1) else (2,e.2.2)

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
@[simp] theorem signedEdgeVertex_type (e : CoreEdge G) (j : Fin 3) : (signedEdgeVertex e j).1=j := by
  fin_cases j <;> simp [signedEdgeVertex]

omit [Fintype G] [AddCommGroup G] in
theorem signedEdgeVertex_mem (e : CoreEdge G) (j : Fin 3) : signedEdgeVertex e j ∈ signedEdgeVerts e := by
  fin_cases j <;> simp [signedEdgeVertex,signedEdgeVerts]

omit [Fintype G] [AddCommGroup G] in
theorem signedEdgeVertex_exists {e : CoreEdge G} {v : PartnerVertex G} (hv : v∈signedEdgeVerts e) :
    ∃ j, signedEdgeVertex e j=v := by
  simp only [signedEdgeVerts,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with hv|hv|hv <;> subst v
  · exact ⟨0,by simp [signedEdgeVertex]⟩
  · exact ⟨1,by simp [signedEdgeVertex]⟩
  · exact ⟨2,by simp [signedEdgeVertex]⟩

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem signedEdgeVertex_injOn {M : Finset (CoreEdge G)} (hM : IsMatching M) (j : Fin 3) :
    (↑M : Set (CoreEdge G)).InjOn (fun e => signedEdgeVertex e j) := by
  intro e he f hf h
  fin_cases j <;> simp [signedEdgeVertex] at h
  · exact hM.injX _ he _ hf h
  · exact hM.injY _ he _ hf h
  · exact hM.injZ _ he _ hf h

/-- The actual ordered pair of type j contributed by an edge at partner index i. -/
def signedAssignedPair {ell : ℕ} (param : Fin ell→G×G) (i : Fin ell) (e : CoreEdge G) (j : Fin 3) :
    PartnerVertex G×PartnerVertex G :=
  (signedEdgeVertex e j,partnerPerm (param i).1 (param i).2 (signedEdgeVertex e j))

/-- Union, across the selected local objects, of the type-j pairs at index i. -/
def assignedPairs {ell : ℕ} (param : Fin ell→G×G) (s : Finset K)
    (M : K→Finset (CoreEdge G)) (idx : K→CoreEdge G→Fin ell) (i : Fin ell) (j : Fin 3) :
    Finset (PartnerVertex G×PartnerVertex G) :=
  s.biUnion (fun k => ((M k).filter (fun e => idx k e=i)).image (fun e => signedAssignedPair param i e j))

omit [Fintype G] [DecidableEq K] in
/-- Disjoint local objects imply no pair is counted twice; the number at any
fixed index is the number of original edges assigned to that index,
independently of the part type. -/
theorem assignedPairs_card {ell : ℕ} (param : Fin ell→G×G) (s : Finset K)
    (M : K→Finset (CoreEdge G)) (idx : K→CoreEdge G→Fin ell) (A : K→LocalMark (PartnerVertex G) (Fin ell))
    (hM : ∀ k∈s, IsMatching (M k))
    (hA : ∀ k∈s, ∀ e∈M k, signedEdgeVerts e⊆(A k).vertices)
    (hd : ∀ k∈s, ∀ l∈s, k≠l → Disjoint (A k).vertices (A l).vertices)
    (i : Fin ell) (j : Fin 3) :
    (assignedPairs param s M idx i j).card = ∑ k∈s, ((M k).filter (fun e => idx k e=i)).card := by
  unfold assignedPairs
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k hk
    apply Finset.card_image_of_injOn
    intro e he f hf h
    apply signedEdgeVertex_injOn (hM k hk) j (Finset.mem_filter.mp (show e∈(M k).filter (fun e => idx k e=i) from he)).1
      (Finset.mem_filter.mp (show f∈(M k).filter (fun e => idx k e=i) from hf)).1
    exact congrArg Prod.fst h
  · intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    intro ab ha hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,heq⟩ := Finset.mem_image.mp hb
    have heM := (Finset.mem_filter.mp he).1
    have hfM := (Finset.mem_filter.mp hf).1
    have h1 := hA k hk e heM (signedEdgeVertex_mem e j)
    have h2 := hA l hl f hfM (signedEdgeVertex_mem f j)
    have heq' : signedEdgeVertex f j=signedEdgeVertex e j := congrArg Prod.fst heq
    exact Finset.disjoint_left.mp (hd k hk l hl hne) h1 (heq' ▸ h2)

omit [Fintype G] [DecidableEq K] in
/-- Consequently all three assigned pair subfamilies at each index have equal size. -/
theorem assignedPairs_balanced {ell : ℕ} (param : Fin ell→G×G) (s : Finset K)
    (M : K→Finset (CoreEdge G)) (idx : K→CoreEdge G→Fin ell) (A : K→LocalMark (PartnerVertex G) (Fin ell))
    (hM : ∀ k∈s, IsMatching (M k))
    (hA : ∀ k∈s, ∀ e∈M k, signedEdgeVerts e⊆(A k).vertices)
    (hd : ∀ k∈s, ∀ l∈s, k≠l → Disjoint (A k).vertices (A l).vertices)
    (i : Fin ell) (j j' : Fin 3) :
    (assignedPairs param s M idx i j).card=(assignedPairs param s M idx i j').card := by
  rw [assignedPairs_card param s M idx A hM hA hd,assignedPairs_card param s M idx A hM hA hd]

omit [Fintype G] in
private theorem coreValid_verts_sub {X Y Z : Finset G} {e : CoreEdge G}
    (h : CoreValid X Y Z ∅ e) : signedEdgeVerts e⊆signedPieceVerts ⟨X,Y,Z⟩ := by
  intro v hv
  obtain ⟨j,rfl⟩ := signedEdgeVertex_exists hv
  obtain ⟨hx,hy,hz,hch,hF⟩ := h
  fin_cases j <;> simp [signedEdgeVertex,mem_signedPieceVerts,hx,hy,hz]

omit [Fintype G] [DecidableEq K] in
/-- Every pair used by a successful local object survives in the appropriate
retained partner family, not just in some unrelated matching. -/
theorem assignedPairs_subset_retained {ell : ℕ} (X Y Z : Finset G) (param : Fin ell→G×G)
    (s : Finset K) (M : K→Finset (CoreEdge G)) (idx : K→CoreEdge G→Fin ell)
    (A : K→LocalMark (PartnerVertex G) (Fin ell)) (ω : Marking (PartnerVertex G) (Fin ell))
    (hgood : ∀ k∈s, goodLocal ω (A k))
    (hOrig : ∀ k∈s, ∀ e∈M k, CoreValid X Y Z ∅ e)
    (hPart : ∀ k∈s, ∀ e∈M k, CoreValid X Y Z ∅ (signedPartnerEdge (param (idx k e)).1 (param (idx k e)).2 e))
    (hMark : ∀ k∈s,∀ e∈M k,∀ v∈signedEdgeVerts e,
      v∈(A k).vertices ∧ partnerPerm (param (idx k e)).1 (param (idx k e)).2 v∈(A k).vertices ∧
      (A k).mark v=(idx k e,true) ∧ (A k).mark (partnerPerm (param (idx k e)).1 (param (idx k e)).2 v)=(idx k e,false))
    (i : Fin ell) (j : Fin 3) : assignedPairs param s M idx i j ⊆
      retainedPairs ω i (signedPartnerPairs X Y Z (param i).1 (param i).2 j) := by
  intro ab hab
  obtain ⟨k,hk,hb⟩ := Finset.mem_biUnion.mp hab
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨heM,hidx⟩ := Finset.mem_filter.mp he
  let v := signedEdgeVertex e j
  let w := partnerPerm (param i).1 (param i).2 v
  obtain ⟨hv,hw,hmv,hmw⟩ := hMark k hk e heM v (signedEdgeVertex_mem e j)
  rw [hidx] at hw hmv hmw
  have hvo : v∈signedPieceVerts ⟨X,Y,Z⟩ := coreValid_verts_sub (hOrig k hk e heM) (signedEdgeVertex_mem e j)
  have hwp : w∈signedPieceVerts ⟨X,Y,Z⟩ := by
    have hp := hPart k hk e heM
    rw [hidx] at hp
    apply coreValid_verts_sub hp
    rw [←signedPartnerEdge_verts]
    exact Finset.mem_image_of_mem _ (signedEdgeVertex_mem e j)
  have hvw : w≠v := by
    intro hh
    change (A k).mark w=(i,false) at hmw
    rw [hh,hmv] at hmw
    simp at hmw
  have hfamily : (v,w)∈signedPartnerPairs X Y Z (param i).1 (param i).2 j :=
    mem_signedPartnerPairs.mpr ⟨hvo,signedEdgeVertex_type e j,hwp,hvw,rfl⟩
  exact retain_of_goodLocal (hgood k hk) hfamily hv hw hmv hmw

/-- Endpoints of a family of oriented pairs. -/
def pairEndVertices {V : Type*} [DecidableEq V] (P : Finset (V×V)) : Finset V :=
  P.biUnion (fun p => {p.1,p.2})

omit [Fintype G] [DecidableEq K] in
/-- The balanced union of assigned pairs covers exactly the selected enlarged
sets, since every edge contributes its original three vertices and their partners. -/
theorem assignedPairs_cover {ell : ℕ} (param : Fin ell→G×G) (s : Finset K)
    (M : K→Finset (CoreEdge G)) (idx : K→CoreEdge G→Fin ell)
    (A : K→LocalMark (PartnerVertex G) (Fin ell))
    (hA : ∀ k∈s, (A k).vertices=(M k).biUnion signedEdgeVerts ∪
      partnerImageUnion (fun i => partnerPerm (param i).1 (param i).2) signedEdgeVerts (M k) (idx k)) :
    (Finset.univ : Finset (Fin ell)).biUnion (fun i => (Finset.univ : Finset (Fin 3)).biUnion (fun j =>
      pairEndVertices (assignedPairs param s M idx i j))) = s.biUnion (fun k => (A k).vertices) := by
  ext v
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨ab,hab,hv⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨k,hk,hK⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨heM,hidx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_biUnion.mpr ⟨k,hk,?_⟩
    rw [hA k hk]
    simp only [Finset.mem_insert,Finset.mem_singleton,signedAssignedPair] at hv
    rcases hv with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,heM,signedEdgeVertex_mem e j⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨e,heM,by rw [hidx]; exact Finset.mem_image_of_mem _ (signedEdgeVertex_mem e j)⟩
  · intro h
    obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp h
    rw [hA k hk] at hv
    have hh : ∃ e∈M k, ∃ j, v=signedEdgeVertex e j ∨
        v=partnerPerm (param (idx k e)).1 (param (idx k e)).2 (signedEdgeVertex e j) := by
      rcases Finset.mem_union.mp hv with h|h
      · obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp h
        obtain ⟨j,hj⟩ := signedEdgeVertex_exists hv
        exact ⟨e,he,j,Or.inl hj.symm⟩
      · obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨j,rfl⟩ := signedEdgeVertex_exists hu
        exact ⟨e,he,j,Or.inr rfl⟩
    obtain ⟨e,he,j,hv⟩ := hh
    let i := idx k e
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨signedAssignedPair param i e j,?_,?_⟩
    · exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩
    · simpa [signedAssignedPair,i] using hv

end DenseCyclicSums
