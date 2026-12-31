module
public import problems.dense_cyclic_sums.lean.TemplateMatching
public import problems.dense_cyclic_sums.lean.AbsorptionGlue

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {P G C : Type*} [DecidableEq P] [DecidableEq G] [DecidableEq C]

/-- The identifiers of the three partner pairs represented by a template edge.
Here P consists of globally distinct pair identifiers, including their types
and indices. -/
def templateEdgePairs (e : Edge P P) : Finset P := {e.1,e.2.1,e.2.2}

@[simp] theorem mem_templateEdgePairs {e : Edge P P} {p : P} :
    p ∈ templateEdgePairs e ↔ p=e.1 ∨ p=e.2.1 ∨ p=e.2.2 := by
  simp [templateEdgePairs]

theorem templateEdgePairs_union (M : Finset (Edge P P)) :
    M.biUnion templateEdgePairs = coveredX M ∪ coveredY M ∪ coveredZ M := by
  ext p
  simp [coveredX,coveredY,coveredZ]
  aesop

theorem templateEdgePairs_disjoint {M : Finset (Edge P P)}
    (hm : IsMatching M) (hxy : Disjoint (coveredX M) (coveredY M))
    (hxz : Disjoint (coveredX M) (coveredZ M))
    (hyz : Disjoint (coveredY M) (coveredZ M)) :
    ∀ e∈M, ∀ e'∈M, e≠e' → Disjoint (templateEdgePairs e) (templateEdgePairs e') := by
  intro e he e' he' hne
  have hx : e.1 ∈ coveredX M := mem_image_of_mem _ he
  have hx' : e'.1 ∈ coveredX M := mem_image_of_mem _ he'
  have hy : e.2.1 ∈ coveredY M := mem_image_of_mem _ he
  have hy' : e'.2.1 ∈ coveredY M := mem_image_of_mem _ he'
  have hz : e.2.2 ∈ coveredZ M := mem_image_of_mem _ he
  have hz' : e'.2.2 ∈ coveredZ M := mem_image_of_mem _ he'
  rw [Finset.disjoint_left]
  intro p hp hp'
  rcases mem_templateEdgePairs.mp hp with rfl|rfl|rfl <;>
    rcases mem_templateEdgePairs.mp hp' with h|h|h
  · exact hne (hm.injX _ he _ he' h)
  · exact Finset.disjoint_left.mp hxy hx (h ▸ hy')
  · exact Finset.disjoint_left.mp hxz hx (h ▸ hz')
  · exact Finset.disjoint_left.mp hxy hx' (h ▸ hy)
  · exact hne (hm.injY _ he _ he' h)
  · exact Finset.disjoint_left.mp hyz hy (h ▸ hz')
  · exact Finset.disjoint_left.mp hxz hx' (h ▸ hz)
  · exact Finset.disjoint_left.mp hyz hy' (h ▸ hz)
  · exact hne (hm.injZ _ he _ he' h)

variable [Add G]

omit [Add G] [DecidableEq G] [DecidableEq C] in
private theorem template_disj_symm {A B : AbsPiece G C} (h : A.disj B) : B.disj A :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

omit [Add G] in
private theorem template_disj_cup_left {A B D : AbsPiece G C} :
    (A.cup B).disj D ↔ A.disj D ∧ B.disj D := by
  simp only [AbsPiece.cup,AbsPiece.disj,Finset.disjoint_union_left]
  tauto

omit [Add G] in
private theorem template_disj_cup_right {A B D : AbsPiece G C} :
    A.disj (B.cup D) ↔ A.disj B ∧ A.disj D := by
  simp only [AbsPiece.cup,AbsPiece.disj,Finset.disjoint_union_right]
  tauto

omit [Add G] in
private theorem template_cup_assoc (A B D : AbsPiece G C) :
    (A.cup B).cup D = A.cup (B.cup D) := by
  cases A; cases B; cases D
  simp [AbsPiece.cup,union_assoc]

omit [Add G] [DecidableEq P] in
private theorem template_piece_disj {Q A B : Finset P} {pair : P → AbsPiece G C}
    (hPP : ∀ a∈Q, ∀ b∈Q, a≠b → (pair a).disj (pair b))
    (hA : A ⊆ Q) (hB : B ⊆ Q) (hD : Disjoint A B) :
    (pieceUnion A pair).disj (pieceUnion B pair) := by
  apply template_disj_symm
  apply piece_disj_union
  intro a ha
  apply template_disj_symm
  apply piece_disj_union
  intro b hb
  exact hPP a (hA ha) b (hB hb) (fun h => Finset.disjoint_left.mp hD ha (h ▸ hb))

omit [Add G] in
private theorem template_piece_partition {D Q : Finset P} (hD : D ⊆ Q)
    (pair : P → AbsPiece G C) :
    (pieceUnion (Q \ D) pair).cup (pieceUnion D pair) = pieceUnion Q pair := by
  have h : Q \ D ∪ D = Q := sdiff_union_of_subset hD
  simp only [pieceUnion,AbsPiece.cup]
  rw [← union_biUnion,← union_biUnion,← union_biUnion,h]

private theorem template_union_projection {α : Type*} [DecidableEq α]
    (E M : Finset (Edge P P)) (hM : M ⊆ E)
    (p : P → Finset α) (r : Edge P P → Finset α) :
    E.biUnion (fun e => if e ∈ M then r e ∪ (templateEdgePairs e).biUnion p else r e) =
      E.biUnion r ∪ (M.biUnion templateEdgePairs).biUnion p := by
  ext x
  simp only [mem_biUnion,mem_union]
  constructor
  · rintro ⟨e,he,h⟩
    by_cases hm : e ∈ M
    · simp only [hm,ite_true,mem_union,mem_biUnion] at h
      rcases h with h | ⟨a,ha,h⟩
      · exact Or.inl ⟨e,he,h⟩
      · exact Or.inr ⟨a,⟨e,hm,ha⟩,h⟩
    · exact Or.inl ⟨e,he,by simpa only [hm,ite_false] using h⟩
  · rintro (⟨e,he,h⟩|⟨a,⟨e,hm,ha⟩,h⟩)
    · refine ⟨e,he,?_⟩
      by_cases hm : e ∈ M
      · simp only [hm,ite_true,mem_union]; exact Or.inl h
      · simpa only [hm,ite_false] using h
    · refine ⟨e,hM hm,?_⟩
      simp only [hm,ite_true,mem_union,mem_biUnion]
      exact Or.inr ⟨a,ha,h⟩

omit [Add G] [DecidableEq G] [DecidableEq C] in
private theorem template_piece_ext {A B : AbsPiece G C}
    (hx : A.x = B.x) (hy : A.y = B.y) (hz : A.z = B.z) : A = B := by
  cases A; cases B; simp_all

omit [Add G] in
private theorem template_piece_union_eq (E M : Finset (Edge P P)) (hM : M ⊆ E)
    (pair : P → AbsPiece G C) (R : Edge P P → AbsPiece G C) :
    pieceUnion E (fun e => if e ∈ M then (R e).cup (pieceUnion (templateEdgePairs e) pair)
      else R e) = (pieceUnion E R).cup (pieceUnion (M.biUnion templateEdgePairs) pair) := by
  classical
  apply template_piece_ext
  · simp only [pieceUnion,AbsPiece.cup,apply_ite AbsPiece.x]
    exact template_union_projection E M hM (fun p => (pair p).x) (fun e => (R e).x)
  · simp only [pieceUnion,AbsPiece.cup,apply_ite AbsPiece.y]
    exact template_union_projection E M hM (fun p => (pair p).y) (fun e => (R e).y)
  · simp only [pieceUnion,AbsPiece.cup,apply_ite AbsPiece.z]
    exact template_union_projection E M hM (fun p => (pair p).z) (fun e => (R e).z)

/-- For every template edge prebuild a disjoint absorber, avoiding every
partner pair. Matching the undeleted pairs selects which absorber uses its
external vertices. All other absorbers use their internal matching. -/
theorem template_patch_matching (I : DenseInstance G C)
    (Q D : Finset P) (E M : Finset (Edge P P)) (pair : P → AbsPiece G C)
    (R : Edge P P → AbsPiece G C)
    (_hD : D ⊆ Q) (hM : M ⊆ E) (hcover : M.biUnion templateEdgePairs = Q \ D)
    (hMd : ∀ e∈M, ∀ f∈M, e≠f → Disjoint (templateEdgePairs e) (templateEdgePairs f))
    (hPP : ∀ a∈Q, ∀ b∈Q, a≠b → (pair a).disj (pair b))
    (hRR : ∀ e∈E, ∀ f∈E, e≠f → (R e).disj (R f))
    (hRP : ∀ e∈E, ∀ p∈Q, (R e).disj (pair p))
    (hAbs : ∀ e∈E, AbsorbsPiece I (R e) (pieceUnion (templateEdgePairs e) pair)) :
    ∃ N, PerfectOn I ((pieceUnion E R).cup (pieceUnion (Q \ D) pair)) N := by
  classical
  let W := fun e => if e ∈ M then (R e).cup (pieceUnion (templateEdgePairs e) pair) else R e
  have hsub : ∀ e ∈ M, templateEdgePairs e ⊆ Q := by
    intro e he p hp
    have h : p ∈ M.biUnion templateEdgePairs := mem_biUnion.mpr ⟨e,he,hp⟩
    rw [hcover] at h
    exact (mem_sdiff.mp h).1
  have hR : ∀ e∈E, ∀ f∈M, (R e).disj (pieceUnion (templateEdgePairs f) pair) :=
    fun e he f hf => piece_disj_union _ _ _ (fun p hp => hRP e he p (hsub f hf hp))
  have hW : ∀ e ∈ E, ∃ N, PerfectOn I (W e) N := by
    intro e he
    by_cases h : e ∈ M
    · simpa [W,h] using (hAbs e he).2.2
    · simpa [W,h] using (hAbs e he).2.1
  have hWd : ∀ e∈E, ∀ f∈E, e≠f → (W e).disj (W f) := by
    intro e he f hf hne
    by_cases h₁ : e ∈ M <;> by_cases h₂ : f ∈ M
    · simp only [W,h₁,h₂,ite_true,template_disj_cup_left,template_disj_cup_right]
      exact ⟨⟨hRR e he f hf hne,template_disj_symm (hR f hf e h₁)⟩,
        hR e he f h₂,
        template_piece_disj hPP (hsub e h₁) (hsub f h₂) (hMd e h₁ f h₂ hne)⟩
    · simp only [W,h₁,h₂,ite_true,ite_false,template_disj_cup_left]
      exact ⟨hRR e he f hf hne,template_disj_symm (hR f hf e h₁)⟩
    · simp only [W,h₁,h₂,ite_true,ite_false,template_disj_cup_right]
      exact ⟨hRR e he f hf hne,hR e he f h₂⟩
    · simpa [W,h₁,h₂] using hRR e he f hf hne
  obtain ⟨N,hN⟩ := perfect_pieceUnion I E W hWd hW
  have hh : pieceUnion E W = (pieceUnion E R).cup (pieceUnion (Q \ D) pair) := by
    simpa [W,hcover] using template_piece_union_eq E M hM pair R
  exact ⟨N,hh ▸ hN⟩

/-- The union of template pair endvertices and all local absorbers absorbs
an external piece whenever the selected deleted partner pairs absorb it.
This is the actual final union step of LWZ §7.3. -/
theorem template_complete_absorber (I : DenseInstance G C)
    (Q D : Finset P) (E M : Finset (Edge P P)) (pair : P → AbsPiece G C)
    (R : Edge P P → AbsPiece G C) (S : AbsPiece G C)
    (hD : D ⊆ Q) (hM : M ⊆ E) (hcover : M.biUnion templateEdgePairs = Q \ D)
    (hMd : ∀ e∈M, ∀ f∈M, e≠f → Disjoint (templateEdgePairs e) (templateEdgePairs f))
    (hPP : ∀ a∈Q, ∀ b∈Q, a≠b → (pair a).disj (pair b))
    (hRR : ∀ e∈E, ∀ f∈E, e≠f → (R e).disj (R f))
    (hRP : ∀ e∈E, ∀ p∈Q, (R e).disj (pair p))
    (hAbs : ∀ e∈E, AbsorbsPiece I (R e) (pieceUnion (templateEdgePairs e) pair))
    (hU : AbsorbsPiece I (pieceUnion D pair) S)
    (hS : ((pieceUnion E R).cup (pieceUnion Q pair)).disj S) :
    AbsorbsPiece I ((pieceUnion E R).cup (pieceUnion Q pair)) S := by
  obtain ⟨N,hN⟩ := template_patch_matching I Q D E M pair R hD hM hcover hMd hPP hRR hRP hAbs
  let V := (pieceUnion E R).cup (pieceUnion (Q \ D) pair)
  let U := pieceUnion D pair
  have hVU : V.disj U := by
    apply template_disj_cup_left.mpr
    refine ⟨?_,template_piece_disj hPP sdiff_subset hD (Finset.disjoint_left.mpr fun _ hp hd => (mem_sdiff.mp hp).2 hd)⟩
    apply template_disj_symm
    apply piece_disj_union
    intro e he
    exact template_disj_symm (piece_disj_union _ _ _ (fun p hp => hRP e he p (hD hp)))
  have hVS : V.disj S := by
    obtain ⟨h₁,h₂⟩ := template_disj_cup_left.mp hS
    apply template_disj_cup_left.mpr
    refine ⟨h₁,?_⟩
    rw [← template_piece_partition hD pair] at h₂
    exact (template_disj_cup_left.mp h₂).1
  obtain ⟨_,⟨A,hA⟩,⟨B,hB⟩⟩ := hU
  have hEq : V.cup U = (pieceUnion E R).cup (pieceUnion Q pair) := by
    dsimp [V,U]
    rw [template_cup_assoc,template_piece_partition hD pair]
  refine ⟨hS,⟨N∪A,?_⟩,⟨N∪B,?_⟩⟩
  · rw [← hEq]
    exact perfect_union_disj hN hA hVU
  · rw [← hEq,template_cup_assoc]
    exact perfect_union_disj hN hB (template_disj_cup_right.mpr ⟨hVU,hVS⟩)

end DenseCyclicSums
