module
public import problems.dense_cyclic_sums.lean.TemplateAssembly
public import problems.dense_cyclic_sums.lean.PartnerTriple
public import problems.dense_cyclic_sums.lean.SignedPairExtension

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {G C : Type*} [DecidableEq G] [DecidableEq C] [AddCommGroup G]

abbrev SignedPairId (G : Type*) := PartnerVertex G × PartnerVertex G

/-- The ordered pair itself is a globally unique identifier, because all
distinct retained or extended pairs have disjoint endpoints. -/
def signedTemplateAll {ell : ℕ} (Q : (Fin ell×Fin 3)→Finset (SignedPairId G)) :
    Finset (SignedPairId G) :=
  univ.biUnion (fun i : Fin ell => Q (i,0)) ∪
    univ.biUnion (fun i : Fin ell => Q (i,1)) ∪
    univ.biUnion (fun i : Fin ell => Q (i,2))

omit [DecidableEq C] [AddCommGroup G] in
lemma mem_signedTemplateAll {ell : ℕ} {Q : (Fin ell×Fin 3)→Finset (SignedPairId G)} {a : SignedPairId G} :
    a∈signedTemplateAll Q ↔ ∃ ij, a∈Q ij := by
  simp only [signedTemplateAll,mem_union,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ((⟨i,hi⟩|⟨i,hi⟩)|⟨i,hi⟩)
    · exact ⟨(i,0),hi⟩
    · exact ⟨(i,1),hi⟩
    · exact ⟨(i,2),hi⟩
  · rintro ⟨⟨i,j⟩,h⟩
    fin_cases j
    · exact Or.inl (Or.inl ⟨i,h⟩)
    · exact Or.inl (Or.inr ⟨i,h⟩)
    · exact Or.inr ⟨i,h⟩

omit [DecidableEq C] [AddCommGroup G] in
lemma signedTemplateAll_mono {ell : ℕ} {Q R : (Fin ell×Fin 3)→Finset (SignedPairId G)}
    (h : ∀ ij,Q ij⊆R ij) : signedTemplateAll Q⊆signedTemplateAll R := by
  intro a ha
  obtain ⟨ij,ha⟩ := mem_signedTemplateAll.mp ha
  exact mem_signedTemplateAll.mpr ⟨ij,h ij ha⟩

omit [DecidableEq C] [AddCommGroup G] in
private lemma signedTemplate_ids_disjoint {ell : ℕ} {Q : (Fin ell×Fin 3)→Finset (SignedPairId G)}
    (h : PairFamilyDisjoint Q) {i j : Fin ell×Fin 3} (hne : i≠j) : Disjoint (Q i) (Q j) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact Finset.disjoint_left.mp (h i j a a ha hb (Or.inl hne)) (mem_insert_self _ _) (mem_insert_self _ _)

omit [DecidableEq C] [AddCommGroup G] in
private lemma signedTemplate_types_disjoint {ell : ℕ} {Q : (Fin ell×Fin 3)→Finset (SignedPairId G)}
    (h : PairFamilyDisjoint Q) {j k : Fin 3} (hne : j≠k) :
    Disjoint (univ.biUnion (fun i : Fin ell=>Q (i,j))) (univ.biUnion (fun i : Fin ell=>Q (i,k))) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨i,_,ha⟩ := mem_biUnion.mp ha
  obtain ⟨i',_,hb⟩ := mem_biUnion.mp hb
  exact Finset.disjoint_left.mp (signedTemplate_ids_disjoint h (fun H => hne (congrArg Prod.snd H))) ha hb

omit [DecidableEq C] [AddCommGroup G] in
lemma signedTemplate_partDisjoint {ell : ℕ} {Q : (Fin ell×Fin 3)→Finset (SignedPairId G)}
    (h : PairFamilyDisjoint Q) : TemplatePartDisjoint univ (fun i : Fin ell => Q (i,0))
      (fun i => Q (i,1)) (fun i => Q (i,2)) := by
  refine ⟨?_,?_,?_,signedTemplate_types_disjoint h (by decide),
    signedTemplate_types_disjoint h (by decide),signedTemplate_types_disjoint h (by decide)⟩
  all_goals
    intro i _ j _ hne
    exact signedTemplate_ids_disjoint h (fun he => hne (congrArg Prod.fst he))

/-- Actual clone piece represented by a signed ordered pair. -/
def signedTemplatePair (f : G→C) (a : SignedPairId G) : AbsPiece G C :=
  liftSignedPiece f (signedPairPiece a)

omit [DecidableEq C] in
lemma signedTemplatePair_sub {ell : ℕ} {X Y Z : Finset G} {param : Fin ell→G×G}
    {Q : (Fin ell×Fin 3)→Finset (SignedPairId G)}
    (hQ : ∀ ij,Q ij⊆signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2)
    {a : SignedPairId G} (ha : a∈signedTemplateAll Q) : (signedPairPiece a).sub ⟨X,Y,Z⟩ := by
  obtain ⟨ij,ha⟩ := mem_signedTemplateAll.mp ha
  exact signedPairPiece_sub (hQ ij ha)

lemma signedTemplatePair_disjoint (I : DenseInstance G C) (f : G→C)
    {ell : ℕ} {X Y Z : Finset G} {param : Fin ell→G×G}
    {Q : (Fin ell×Fin 3)→Finset (SignedPairId G)}
    (hQ : ∀ ij,Q ij⊆signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2)
    (hd : PairFamilyDisjoint Q) (hf : ∀ x∈X,I.label (f x)=x)
    {a b : SignedPairId G} (ha : a∈signedTemplateAll Q) (hb : b∈signedTemplateAll Q) (hne : a≠b) :
    (signedTemplatePair f a).disj (signedTemplatePair f b) := by
  have ha' := signedTemplatePair_sub hQ ha
  have hb' := signedTemplatePair_sub hQ hb
  obtain ⟨i,ha⟩ := mem_signedTemplateAll.mp ha
  obtain ⟨j,hb⟩ := mem_signedTemplateAll.mp hb
  exact liftSignedPiece_disjoint I f (signedPairPiece_disjoint (hd i j a b ha hb (Or.inr hne)))
    (fun x hx=>hf x (ha'.1 hx)) (fun x hx=>hf x (hb'.1 hx))

lemma signedTemplatePair_size (f : G→C) (a : SignedPairId G) :
    templateVertexCount (signedTemplatePair f a)≤2 := by
  have h := signedPieceVerts_card (signedPairPiece a)
  rw [signedPairPiece_verts] at h
  have hX : ((signedPairPiece a).x.image f).card≤(signedPairPiece a).x.card := card_image_le
  have hZ : ((signedPairPiece a).z.image Neg.neg).card≤(signedPairPiece a).z.card := card_image_le
  have hp : ({a.1,a.2}:Finset (PartnerVertex G)).card≤2 := (card_insert_le _ _).trans (by simp)
  unfold signedTemplatePair templateVertexCount liftSignedPiece
  dsimp
  omega

/-- Every actual template edge has the pair-piece union of one same-index
partner pair of each type, and that piece is balanced of size 2 and has
zero charge. -/
lemma signedTemplateEdge_balanced (I : DenseInstance G C) (f : G→C)
    {ell : ℕ} {X Y Z : Finset G} {param : Fin ell→G×G}
    {Q : (Fin ell×Fin 3)→Finset (SignedPairId G)}
    (hQ : ∀ ij,Q ij⊆signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2)
    (hd : PairFamilyDisjoint Q) (hf : ∀ x∈X,f x∈I.X ∧ I.label (f x)=x)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    {E F : Fin ell→Finset (SignedPairId G×SignedPairId G)} {e : Edge (SignedPairId G) (SignedPairId G)}
    (he : e∈templateFamilyEdges univ (fun i=>Q (i,0)) (fun i=>Q (i,1)) (fun i=>Q (i,2)) E F) :
    let P := pieceUnion (templateEdgePairs e) (signedTemplatePair f)
    P.sub (instancePiece I) ∧ P.x.card=2 ∧ P.y.card=2 ∧ P.z.card=2 ∧ pieceCharge I P=0 := by
  obtain ⟨i,_,he⟩ := mem_biUnion.mp he
  have h := mem_templateTriples.mp he
  have ha := hQ (i,0) h.1
  have hb := hQ (i,1) h.2.1
  have hc := hQ (i,2) h.2.2.1
  have hac := signedPairPiece_disjoint (hd (i,0) (i,2) e.1 e.2.2 h.1 h.2.2.1 (Or.inl (by simp)))
  have hres := lift_signed_partner_triple I f ha hb hc hac hf hy hz
  have heq : pieceUnion (templateEdgePairs e) (signedTemplatePair f) =
      liftSignedPiece f (((signedPairPiece e.1).cup (signedPairPiece e.2.1)).cup (signedPairPiece e.2.2)) := by
    simp only [templateEdgePairs,pieceUnion_insert,signedTemplatePair,liftSignedPiece_cup]
    apply absPiece_ext <;> simp [pieceUnion,AbsPiece.cup,signedTemplatePair,union_assoc]
  simpa only [heq] using hres

/-- The occupied signed endpoints, then lifted to actual clone vertices, are
exactly the vertices of the pair-piece union. This also applies to the
selected balanced subfamilies, not just the full template. -/
lemma signedTemplate_tag_occupied (f : G→C) {ell : ℕ}
    (Q : (Fin ell×Fin 3)→Finset (SignedPairId G)) :
    tagPiece (pieceUnion (signedTemplateAll Q) (signedTemplatePair f)) =
      (occupiedPairs Q).image (liftPartnerVertex f) := by
  rw [tag_pieceUnion]
  ext v
  simp only [signedTemplatePair,← liftPartnerVertex_tag,signedPairPiece_verts,
    mem_biUnion,mem_image,mem_signedTemplateAll,occupiedPairs,pairEndVertices]
  constructor
  · rintro ⟨a,⟨ij,ha⟩,x,hx,rfl⟩
    exact ⟨x,⟨ij,mem_univ _,a,ha,hx⟩,rfl⟩
  · rintro ⟨x,⟨ij,_,a,ha,hx⟩,rfl⟩
    exact ⟨a,⟨ij,ha⟩,x,hx,rfl⟩

omit [DecidableEq C] [AddCommGroup G] in
lemma signedTemplate_occupied_nested {ell : ℕ}
    (Q : (Fin ell×Fin 3)→Finset (SignedPairId G)) :
    occupiedPairs Q = (univ : Finset (Fin ell)).biUnion (fun i => (univ : Finset (Fin 3)).biUnion
      (fun j => pairEndVertices (Q (i,j)))) := by
  ext v
  simp only [occupiedPairs,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,j⟩,h⟩; exact ⟨i,j,h⟩
  · rintro ⟨i,j,h⟩; exact ⟨(i,j),h⟩

end DenseCyclicSums
