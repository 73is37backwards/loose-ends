module
public import problems.dense_cyclic_sums.lean.CoreSwitch
public import problems.dense_cyclic_sums.lean.MarkedSelection

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

abbrev PartnerVertex (G : Type*) := Fin 3 × G

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The bijection in source §7.1, in signed additive coordinates. -/
def partnerMap (s t : G) (v : PartnerVertex G) : PartnerVertex G :=
  if v.1=0 then (2,-t-v.2) else if v.1=1 then (1,t-s-v.2) else (0,s-v.2)

omit [DecidableEq G] in
theorem partnerMap_inverse (s t : G) (v : PartnerVertex G) :
    partnerMap (-t) (-s) (partnerMap s t v)=v := by
  obtain ⟨j,x⟩ := v
  fin_cases j
  · simp [partnerMap]
  · simp [partnerMap]
    abel
  · simp [partnerMap]

/-- All partner maps are genuine permutations of the full signed vertex set,
including vertices outside the core. -/
def partnerPerm (s t : G) : PartnerVertex G ≃ PartnerVertex G where
  toFun := partnerMap s t
  invFun := partnerMap (-t) (-s)
  left_inv := partnerMap_inverse s t
  right_inv := by
    intro v
    simpa using partnerMap_inverse (-t) (-s) v

def signedEdgeVerts (e : CoreEdge G) : Finset (PartnerVertex G) :=
  {(0,e.1),(1,e.2.1),(2,e.2.2)}

def signedPartnerEdge (s t : G) (e : CoreEdge G) : CoreEdge G :=
  (s-e.2.2,t-s-e.2.1,-t-e.1)

omit [DecidableEq G] in
theorem signedPartnerEdge_zero {s t : G} {e : CoreEdge G}
    (h : e.1+e.2.1+e.2.2=0) :
    (signedPartnerEdge s t e).1+(signedPartnerEdge s t e).2.1+
      (signedPartnerEdge s t e).2.2=0 := by
  change s-e.2.2+(t-s-e.2.1)+(-t-e.1)=0
  calc
    _ = -(e.1+e.2.1+e.2.2) := by abel
    _ = 0 := by rw [h,neg_zero]

omit [AddCommGroup G] in
theorem signedEdgeVerts_card (e : CoreEdge G) : (signedEdgeVerts e).card=3 := by
  simp [signedEdgeVerts]

theorem signedPartnerEdge_verts (s t : G) (e : CoreEdge G) :
    (signedEdgeVerts e).image (partnerPerm s t) = signedEdgeVerts (signedPartnerEdge s t e) := by
  ext v
  simp [signedEdgeVerts,signedPartnerEdge,partnerPerm,partnerMap]
  tauto

/-- Core vertices, with type tags kept separate. -/
def signedPieceVerts (P : AbsPiece G G) : Finset (PartnerVertex G) :=
  (P.x.image (fun a => (0,a)))∪(P.y.image (fun b => (1,b)))∪(P.z.image (fun c => (2,c)))

omit [AddCommGroup G] in
theorem mem_signedPieceVerts (P : AbsPiece G G) (v : PartnerVertex G) :
    v∈signedPieceVerts P ↔
      (v.1=0 ∧ v.2∈P.x) ∨ (v.1=1 ∧ v.2∈P.y) ∨ (v.1=2 ∧ v.2∈P.z) := by
  obtain ⟨j,a⟩ := v
  simp [signedPieceVerts,Prod.ext_iff,and_comm,eq_comm]

omit [AddCommGroup G] in
theorem signedPieceVerts_card (P : AbsPiece G G) :
    (signedPieceVerts P).card=P.x.card+P.y.card+P.z.card := by
  have hc (j : Fin 3) (A : Finset G) : (A.image (fun a => (j,a))).card=A.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hd (j k : Fin 3) (h : j≠k) (A B : Finset G) :
      Disjoint (A.image (fun a => (j,a))) (B.image (fun b => (k,b))) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hw
    exact h (congrArg Prod.fst (ha'.trans hb'.symm))
  unfold signedPieceVerts
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd 0 2 (by decide) _ _,hd 1 2 (by decide) _ _⟩),
    card_union_of_disjoint (hd 0 1 (by decide) _ _),hc,hc,hc]

omit [AddCommGroup G] in
theorem signedPieceVerts_disj (P Q : AbsPiece G G) :
    Disjoint (signedPieceVerts P) (signedPieceVerts Q) ↔ P.disj Q := by
  simp only [AbsPiece.disj,Finset.disjoint_left]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a ha hb
      exact h ((mem_signedPieceVerts P (0,a)).2 (Or.inl ⟨rfl,ha⟩))
        ((mem_signedPieceVerts Q (0,a)).2 (Or.inl ⟨rfl,hb⟩))
    · intro a ha hb
      exact h ((mem_signedPieceVerts P (1,a)).2 (Or.inr (Or.inl ⟨rfl,ha⟩)))
        ((mem_signedPieceVerts Q (1,a)).2 (Or.inr (Or.inl ⟨rfl,hb⟩)))
    · intro a ha hb
      exact h ((mem_signedPieceVerts P (2,a)).2 (Or.inr (Or.inr ⟨rfl,ha⟩)))
        ((mem_signedPieceVerts Q (2,a)).2 (Or.inr (Or.inr ⟨rfl,hb⟩)))
  · intro h v hv hw
    rcases (mem_signedPieceVerts P v).1 hv with ⟨hj,ha⟩|⟨hj,ha⟩|⟨hj,ha⟩
    · have hq : v.2∈Q.x := by simpa [mem_signedPieceVerts,hj] using hw
      exact h.1 ha hq
    · have hq : v.2∈Q.y := by simpa [mem_signedPieceVerts,hj] using hw
      exact h.2.1 ha hq
    · have hq : v.2∈Q.z := by simpa [mem_signedPieceVerts,hj] using hw
      exact h.2.2 ha hq

theorem signedEdgeVerts_union (M : Finset (CoreEdge G)) :
    M.biUnion signedEdgeVerts = signedPieceVerts (edgePiece M) := by
  ext v
  obtain ⟨j,a⟩ := v
  fin_cases j <;> simp [signedPieceVerts,edgePiece,signedEdgeVerts,Prod.ext_iff,eq_comm]

omit [AddCommGroup G] in
theorem signedEdgeVerts_disjoint {M : Finset (CoreEdge G)} (hM : IsMatching M)
    {e f : CoreEdge G} (he : e∈M) (hf : f∈M) (hne : e≠f) :
    Disjoint (signedEdgeVerts e) (signedEdgeVerts f) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨j,a⟩ := v
  fin_cases j <;> simp [signedEdgeVerts,Prod.ext_iff] at hv hw
  · exact hne (hM.injX _ he _ hf (hv.symm.trans hw))
  · exact hne (hM.injY _ he _ hf (hv.symm.trans hw))
  · exact hne (hM.injZ _ he _ hf (hv.symm.trans hw))

variable [Fintype G]

/-- The literal partner pair families: all valid, nonfixed ordered vertex
pairs of a given original type. -/
def signedPartnerPairs (X Y Z : Finset G) (s t : G) (j : Fin 3) :
    Finset (PartnerVertex G × PartnerVertex G) :=
  ((signedPieceVerts ⟨X,Y,Z⟩).filter (fun v =>
    v.1=j ∧ partnerPerm s t v∈signedPieceVerts ⟨X,Y,Z⟩ ∧ partnerPerm s t v≠v)).image
      (fun v => (v,partnerPerm s t v))

omit [Fintype G] in
theorem mem_signedPartnerPairs {X Y Z : Finset G} {s t : G} {j : Fin 3}
    {ab : PartnerVertex G×PartnerVertex G} :
    ab∈signedPartnerPairs X Y Z s t j ↔
      ab.1∈signedPieceVerts ⟨X,Y,Z⟩ ∧ ab.1.1=j ∧
      ab.2∈signedPieceVerts ⟨X,Y,Z⟩ ∧ ab.2≠ab.1 ∧ ab.2=partnerPerm s t ab.1 := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
    obtain ⟨hv,hj,hp,hn⟩ := Finset.mem_filter.mp hv
    rw [←he]
    exact ⟨hv,hj,hp,hn,rfl⟩
  · rintro ⟨ha,hj,hb,hn,he⟩
    exact Finset.mem_image.mpr ⟨ab.1,Finset.mem_filter.mpr ⟨ha,hj,he ▸ hb,he ▸ hn⟩,Prod.ext rfl he.symm⟩

omit [Fintype G] in
theorem signedPartnerPairs_inj {X Y Z : Finset G} {s t : G}
    {j j' : Fin 3} {ab cd : PartnerVertex G×PartnerVertex G}
    (ha : ab∈signedPartnerPairs X Y Z s t j)
    (hb : cd∈signedPartnerPairs X Y Z s t j')
    (hh : ab.1=cd.1 ∨ ab.2=cd.2) : j=j' ∧ ab=cd := by
  obtain ⟨ha,hj,hap,han,hae⟩ := mem_signedPartnerPairs.mp ha
  obtain ⟨hb,hj',hbp,hbn,hbe⟩ := mem_signedPartnerPairs.mp hb
  have h : ab.1=cd.1 := by
    rcases hh with h|h
    · exact h
    · exact (partnerPerm s t).injective (hae.symm.trans (h.trans hbe))
  exact ⟨hj.symm.trans ((congrArg Prod.fst h).trans hj'),Prod.ext h (hae.trans ((congrArg (partnerPerm s t) h).trans hbe.symm))⟩

theorem signedPartnerPairs_card (X Y Z : Finset G) (s t : G) (j : Fin 3) :
    (signedPartnerPairs X Y Z s t j).card≤Fintype.card G := by
  apply Finset.card_le_card_of_injOn (fun ab : PartnerVertex G×PartnerVertex G => ab.1.2)
    (t:=(univ:Finset G))
  · intro a _
    exact mem_univ _
  · intro a ha b hb he
    have h1 := (mem_signedPartnerPairs.mp ha).2.1
    have h2 := (mem_signedPartnerPairs.mp hb).2.1
    exact (signedPartnerPairs_inj ha hb (Or.inl (Prod.ext (h1.trans h2.symm) he))).2

/-- A core edge with the complete property called "good" in source Lemma 7.1. -/
def PartnerGood (X Y Z : Finset G) {ell : ℕ} (param : Fin ell→G×G)
    (ε : ℝ) (e : CoreEdge G) : Prop :=
  ∃ J : Finset (Fin ell), ε*(ell:ℝ)/4≤J.card ∧
    (∀ i∈J, CoreValid X Y Z ∅ (signedPartnerEdge (param i).1 (param i).2 e) ∧
      Disjoint (signedEdgeVerts e) (signedEdgeVerts (signedPartnerEdge (param i).1 (param i).2 e))) ∧
    ∀ i∈J, ∀ j∈J, i≠j →
      Disjoint (signedEdgeVerts (signedPartnerEdge (param i).1 (param i).2 e))
        (signedEdgeVerts (signedPartnerEdge (param j).1 (param j).2 e))

def allSignedEdges (X Y Z : Finset G) : Finset (CoreEdge G) :=
  (X×ˢ(Y×ˢ Z)).filter (fun e => e.1+e.2.1+e.2.2=0)

omit [Fintype G] in
theorem mem_allSignedEdges {X Y Z : Finset G} {e : CoreEdge G} :
    e∈allSignedEdges X Y Z ↔ CoreValid X Y Z ∅ e := by
  simp [allSignedEdges,CoreValid,and_assoc]

def partnerBadEdges (X Y Z : Finset G) {ell : ℕ} (param : Fin ell→G×G) (ε : ℝ) :
    Finset (CoreEdge G) := by
  classical
  exact (allSignedEdges X Y Z).filter (fun e => ¬PartnerGood X Y Z param ε e)

/-- Exactly the conclusions of the published partner lemma for ordinary
distinct-label host sets. No clone-level absorption is assumed here. -/
structure SourcePartnerData (X Y Z : Finset G) (ell : ℕ) (ε : ℝ) where
  param : Fin ell→G×G
  distinct : Function.Injective param
  pairCount : ∀ i j, ε*(Fintype.card G:ℝ) ≤
    ((signedPartnerPairs X Y Z (param i).1 (param i).2 j).card:ℝ)
  badCount : ((partnerBadEdges X Y Z param ε).card:ℝ) ≤
    (Fintype.card G:ℝ)^2/(ell:ℝ)

/-- The literal asymptotic statement of Lu--Wang--Zhang Lemma 7.1,
specialized to finite abelian groups. -/
def SourcePartnerLemma : Prop :=
  ∀ ε : ℝ, 0<ε → ε<1/2 → ∃ L : ℕ, ∀ ell≥L, ∃ N : ℕ,
    ∀ {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
      (X Y Z : Finset G), N≤Fintype.card G →
      (1/2+ε)*(Fintype.card G:ℝ)≤X.card →
      (1/2+ε)*(Fintype.card G:ℝ)≤Y.card →
      (1/2+ε)*(Fintype.card G:ℝ)≤Z.card →
      Nonempty (SourcePartnerData X Y Z ell ε)

end DenseCyclicSums
