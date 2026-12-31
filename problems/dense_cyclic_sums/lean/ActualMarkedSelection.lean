module
public import problems.dense_cyclic_sums.lean.MarkedCandidateAdapter
public import problems.dense_cyclic_sums.lean.CatalogueBalance
public import problems.dense_cyclic_sums.lean.SignedTemplateSelected
public import problems.dense_cyclic_sums.lean.ExternalEnumeration

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G C : Type*} [Fintype G] [DecidableEq G] [DecidableEq C] [AddCommGroup G]

/-- The selected successful local objects, with their actual lifted vertex
sets. The types keep all occurrence identities, and the tagged signed supports
are linked to the exact physical matching witnesses. -/
structure MarkedSelectionWitness (I : DenseInstance G C) {X Y Z : Finset G}
    {ell : ℕ} {param : Fin ell→G×G} {ε β : ℝ} {D q N : ℕ}
    (Cat : SourceMarkedCatalogue X Y Z param ε β D q N) (rep : G→C)
    (S : AbsPiece G C) (K : Type*) [Fintype K] where
  form : K→SourceForm X Y Z
  index : K→Fin q
  physical : K→AbsPiece G C
  good : ∀ k,index k∈Cat.s (form k)
  disj : ∀ k l,k≠l→Disjoint (Cat.A (form k) (index k)).vertices (Cat.A (form l) (index l)).vertices
  tag : ∀ k,tagPiece (physical k)=(Cat.A (form k) (index k)).vertices.image (liftPartnerVertex rep)
  absorbs : AbsorbsPiece I (pieceUnion univ physical) S

/-- Exactly the retained balanced family conclusion used by the final
Montgomery template completion. -/
def BalancedMarkedAbsorption (I : DenseInstance G C) {X Y Z : Finset G}
    {ell : ℕ} {param : Fin ell→G×G} {ε β : ℝ} {D q N : ℕ}
    (Cat : SourceMarkedCatalogue X Y Z param ε β D q N) (rep : G→C)
    (S : AbsPiece G C) : Prop :=
  ∃ D' : (Fin ell×Fin 3)→Finset (SignedPairId G),
    (∀ ij,D' ij⊆retainedPairs Cat.ω ij.1 (signedPartnerPairs X Y Z
      (param ij.1).1 (param ij.1).2 ij.2)) ∧
    (∀ i,(D' (i,0)).card=(D' (i,1)).card) ∧
    (∀ i,(D' (i,0)).card=(D' (i,2)).card) ∧
    AbsorbsPiece I (pieceUnion (signedTemplateAll D') (signedTemplatePair rep)) S

/-- The marked-pair counting theorem identifies the union of the selected
signed pair endpoints with the actual physical helper piece. Thus the
physical absorption witness gives the balanced retained-family conclusion. -/
theorem MarkedSelectionWitness.to_balanced (I : DenseInstance G C) {X Y Z : Finset G}
    {ell : ℕ} {param : Fin ell→G×G} {ε β : ℝ} {D q N : ℕ}
    {Cat : SourceMarkedCatalogue X Y Z param ε β D q N} {rep : G→C}
    {S : AbsPiece G C} {K : Type*} [Fintype K]
    (W : MarkedSelectionWitness I Cat rep S K) : BalancedMarkedAbsorption I Cat rep S := by
  classical
  obtain ⟨B,hB,hbal,hcover⟩ := Cat.balanced_selection (univ : Finset K) W.form W.index
    (fun k _=>W.good k) (fun k _ l _ hne=>W.disj k l hne)
  let D' : (Fin ell×Fin 3)→Finset (SignedPairId G) := fun ij => B ij.1 ij.2
  have htag : tagPiece (pieceUnion (signedTemplateAll D') (signedTemplatePair rep)) =
      tagPiece (pieceUnion (univ : Finset K) W.physical) := by
    rw [signedTemplate_tag_occupied,signedTemplate_occupied_nested]
    change ((univ : Finset (Fin ell)).biUnion (fun i => (univ : Finset (Fin 3)).biUnion
      (fun a => pairEndVertices (B i a)))).image (liftPartnerVertex rep) = _
    rw [hcover,tag_pieceUnion]
    simp_rw [W.tag]
    ext v
    simp only [mem_image,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨u,⟨k,hk⟩,rfl⟩
      exact ⟨k,u,hk,rfl⟩
    · rintro ⟨k,u,hu,rfl⟩
      exact ⟨u,⟨k,hu⟩,rfl⟩
  have heq := signedTemplate_tag_inj htag
  refine ⟨D',fun ij=>hB ij.1 ij.2,fun i=>hbal i 0 1,fun i=>hbal i 0 2,?_⟩
  rw [heq]
  exact W.absorbs

/-- The empty external piece is absorbed by the empty family; no nonempty
formal chain or candidate selection is invoked in this case. -/
theorem balancedMarkedAbsorption_empty (I : DenseInstance G C) {X Y Z : Finset G}
    {ell : ℕ} {param : Fin ell→G×G} {ε β : ℝ} {D q N : ℕ}
    (Cat : SourceMarkedCatalogue X Y Z param ε β D q N) (rep : G→C) :
    BalancedMarkedAbsorption I Cat rep AbsPiece.empty := by
  classical
  let E : (Fin ell×Fin 3)→Finset (SignedPairId G) := fun _=>∅
  refine ⟨E,fun _=>empty_subset _,fun _=>rfl,fun _=>rfl,?_⟩
  have hE : signedTemplateAll E=∅ := by
    ext a
    simp [signedTemplateAll,E]
  rw [hE,pieceUnion_empty]
  have hp : PerfectOn I AbsPiece.empty (∅ : Finset (Edge G C)) := by
    refine ⟨empty_subset _,?_,?_⟩
    · constructor <;> simp
    · simp [edgePiece,AbsPiece.empty]
  exact ⟨by simp [AbsPiece.disj,AbsPiece.empty],⟨∅,hp⟩,
    ⟨∅,by simpa [AbsPiece.cup,AbsPiece.empty] using hp⟩⟩

/-- Enumeration of a nonempty balanced external piece, keeping the three
classes distinct and all occurrence indices injective. -/
structure PieceEnumeration (I : DenseInstance G C) (S : AbsPiece G C) (m : ℕ) where
  x : Fin m→C
  y : Fin m→G
  z : Fin m→G
  x_mem : ∀ i,x i∈I.X
  y_mem : ∀ i,y i∈I.Y
  z_mem : ∀ i,z i∈I.Z
  x_inj : Function.Injective x
  y_inj : Function.Injective y
  z_inj : Function.Injective z
  piece_eq : pieceUnion univ (externalPhysical x y z)=S
  charge : ∑ i, (I.label (x i)+y i+(-z i))=0

private theorem enum_image_eq {J : Type*} [DecidableEq J] (A : Finset J) {m : ℕ} (hm : A.card=m) :
    (univ : Finset (Fin m)).image (enumFinset A hm)=A := by
  classical
  ext a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact enumFinset_mem A hm i
  · intro h
    obtain ⟨i,hi⟩ := enumFinset_surjective A hm a h
    exact mem_image.mpr ⟨i,mem_univ i,hi⟩

omit [Fintype G] in
theorem enumerate_balanced_piece (I : DenseInstance G C) (S : AbsPiece G C) (m : ℕ)
    (hsub : S.sub (instancePiece I)) (hx : S.x.card=m) (hy : S.y.card=m) (hz : S.z.card=m)
    (hcharge : pieceCharge I S=0) : Nonempty (PieceEnumeration I S m) := by
  classical
  let x := enumFinset S.x hx
  let y := enumFinset S.y hy
  let z := enumFinset S.z hz
  refine ⟨⟨x,y,z,fun i=>hsub.1 (enumFinset_mem S.x hx i),
    fun i=>hsub.2.1 (enumFinset_mem S.y hy i),fun i=>hsub.2.2 (enumFinset_mem S.z hz i),
    enumFinset_injective S.x hx,enumFinset_injective S.y hy,enumFinset_injective S.z hz,?_,?_⟩⟩
  · rw [externalPhysical_union,enum_image_eq S.x hx,enum_image_eq S.y hy,enum_image_eq S.z hz]
  · rw [sum_add_distrib,sum_add_distrib,show (∑ i : Fin m, I.label (x i))=∑ a∈S.x,I.label a from sum_enumFinset S.x hx I.label,
      show (∑ i : Fin m, y i)=∑ a∈S.y,a from sum_enumFinset S.y hy id,
      sum_neg_distrib,show (∑ i : Fin m,z i)=∑ a∈S.z,a from sum_enumFinset S.z hz id]
    exact (by simpa [pieceCharge,DenseInstance.charge,sub_eq_add_neg] using hcharge)

/-- Empty or nonempty balanced piece: enumerated marked witnesses suffice to
close the entire actual marked absorption interface. The witness-producing
step is constructed using the two-phase greedy lemma and the marked catalogue. -/
theorem balanced_marked_from_enumerated (I : DenseInstance G C) {X Y Z : Finset G}
    {ell : ℕ} {param : Fin ell→G×G} {ε β : ℝ} {D q N : ℕ}
    (Cat : SourceMarkedCatalogue X Y Z param ε β D q N) (rep : G→C)
    (S : AbsPiece G C) (hsub : S.sub (instancePiece I))
    (hxy : S.x.card=S.y.card) (hxz : S.x.card=S.z.card) (hcharge : pieceCharge I S=0)
    (W : ∀ m : ℕ, S.x.card=m+1 → ∀ _E : PieceEnumeration I S (m+1),
      Nonempty (MarkedSelectionWitness I Cat rep S (FormalActive (m+1) ⊕ (Fin (m+1)×Bool)))) :
    BalancedMarkedAbsorption I Cat rep S := by
  cases h : S.x.card with
  | zero =>
    have he : S=AbsPiece.empty := by
      apply absPiece_ext <;> simp [AbsPiece.empty,Finset.card_eq_zero.mp h,
        Finset.card_eq_zero.mp (hxy.symm.trans h),Finset.card_eq_zero.mp (hxz.symm.trans h)]
    rw [he]
    exact balancedMarkedAbsorption_empty I Cat rep
  | succ m =>
    obtain ⟨E⟩ := enumerate_balanced_piece I S (m+1) hsub h (hxy.symm.trans h) (hxz.symm.trans h) hcharge
    obtain ⟨W'⟩ := W m h E
    exact W'.to_balanced I

end DenseCyclicSums
