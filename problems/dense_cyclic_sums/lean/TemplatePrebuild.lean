module
public import problems.dense_cyclic_sums.lean.TemplateBudget
public import problems.dense_cyclic_sums.lean.ReplacementGlue

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G C E P : Type*} [DecidableEq G] [DecidableEq C] [DecidableEq E] [DecidableEq P]
  [Add G]

/-- Every template edge needs its own small absorber, even if its external
piece overlaps another template edge. The forbidden set at each stage is all
template-pair vertices and every previously installed absorber. The proof
is deterministic finite induction and uses only the bounded local absorber
theorem on a single external piece. -/
theorem prebuild_disjoint_absorbers (I : DenseInstance G C)
    (F : Finset E) (S : E→AbsPiece G C) (U : AbsPiece G C) (N B : ℕ)
    (hLocal : ∀ e∈F, ∀ ban : AbsPiece G C, templateVertexCount ban≤B →
      ∃ R : AbsPiece G C, R.disj ban ∧ AbsorbsPiece I R (S e) ∧ templateVertexCount R≤N)
    (hbudget : templateVertexCount U+F.card*N≤B) :
    ∃ R : E→AbsPiece G C,
      (∀ e∈F, (R e).disj U) ∧
      (∀ e∈F,∀ f∈F,e≠f→(R e).disj (R f)) ∧
      (∀ e∈F,AbsorbsPiece I (R e) (S e)) ∧
      ∀ e∈F,templateVertexCount (R e)≤N := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _=>AbsPiece.empty,by simp,by simp,by simp,by simp⟩
  | @insert e F he ih =>
    have hsub : F⊆insert e F := Finset.subset_insert _ _
    have hFcard : F.card≤(insert e F).card := Finset.card_le_card hsub
    have hbudget' : templateVertexCount U+F.card*N≤B := by
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hFcard) _).trans hbudget
    obtain ⟨R,hRU,hRR,hRS,hsize⟩ := ih (fun f hf=>hLocal f (hsub hf)) hbudget'
    let V := U.cup (pieceUnion F R)
    have hV : templateVertexCount V≤B := by
      calc
        _ ≤ templateVertexCount U+templateVertexCount (pieceUnion F R) :=
          templateVertexCount_cup _ _
        _ ≤ templateVertexCount U+F.card*N :=
          Nat.add_le_add_left (templateVertexCount_union_bound F R N hsize) _
        _ ≤ B := hbudget'
    obtain ⟨Re,hRe,hReAbs,hReSize⟩ :=
      hLocal e (Finset.mem_insert_self _ _) V hV
    have hReU : Re.disj U := by
      exact ⟨hRe.1.mono_right Finset.subset_union_left,
        hRe.2.1.mono_right Finset.subset_union_left,hRe.2.2.mono_right Finset.subset_union_left⟩
    have hReR (f:E) (hf:f∈F) : Re.disj (R f) := by
      refine ⟨hRe.1.mono_right ?_,hRe.2.1.mono_right ?_,hRe.2.2.mono_right ?_⟩ <;>
        intro a ha <;> apply Finset.mem_union.mpr <;> right <;>
        exact Finset.mem_biUnion.mpr ⟨f,hf,ha⟩
    let R' := Function.update R e Re
    have hRe' : R' e=Re := by simp [R']
    have hR' (f:E) (hf:f∈F) : R' f=R f := by
      have hh : f≠e := fun H=>he (H ▸ hf)
      simp [R',hh]
    refine ⟨R',?_,?_,?_,?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with hf|hf
      · subst f
        rw [hRe']
        exact hReU
      · rw [hR' f hf]
        exact hRU f hf
    · intro f hf g hg hne
      rcases Finset.mem_insert.mp hf with hf|hf
      · subst f
        rcases Finset.mem_insert.mp hg with hg|hg
        · exact False.elim (hne hg.symm)
        · rw [hRe',hR' g hg]
          exact hReR g hg
      · rcases Finset.mem_insert.mp hg with hg|hg
        · subst g
          rw [hR' f hf,hRe']
          exact piece_disj_symm (hReR f hf)
        · rw [hR' f hf,hR' g hg]
          exact hRR f hf g hg hne
    · intro f hf
      rcases Finset.mem_insert.mp hf with hf|hf
      · subst f
        rw [hRe']
        exact hReAbs
      · rw [hR' f hf]
        exact hRS f hf
    · intro f hf
      rcases Finset.mem_insert.mp hf with hf|hf
      · subst f
        rw [hRe']
        exact hReSize
      · rw [hR' f hf]
        exact hsize f hf

/-- Direct interface for the final template union. Each edge absorber is
built around its own external triple of pair IDs, avoiding all pair endpoints
and every other absorber. -/
theorem prebuild_template_absorbers (I : DenseInstance G C)
    (Q : Finset P) (F : Finset (Edge P P)) (pair : P→AbsPiece G C)
    (N B : ℕ)
    (hLocal : ∀ e∈F, ∀ ban : AbsPiece G C, templateVertexCount ban≤B →
      ∃ R : AbsPiece G C, R.disj ban ∧
        AbsorbsPiece I R (pieceUnion (templateEdgePairs e) pair) ∧ templateVertexCount R≤N)
    (hbudget : templateVertexCount (pieceUnion Q pair)+F.card*N≤B) :
    ∃ R : Edge P P→AbsPiece G C,
      (∀ e∈F,∀ p∈Q,(R e).disj (pair p)) ∧
      (∀ e∈F,∀ f∈F,e≠f→(R e).disj (R f)) ∧
      (∀ e∈F,AbsorbsPiece I (R e) (pieceUnion (templateEdgePairs e) pair)) ∧
      ∀ e∈F,templateVertexCount (R e)≤N := by
  obtain ⟨R,hRU,hRR,hAbs,hsize⟩ := prebuild_disjoint_absorbers I F
    (fun e => pieceUnion (templateEdgePairs e) pair) (pieceUnion Q pair) N B hLocal hbudget
  refine ⟨R,?_,hRR,hAbs,hsize⟩
  intro e he p hp
  have H := hRU e he
  refine ⟨H.1.mono_right ?_,H.2.1.mono_right ?_,H.2.2.mono_right ?_⟩ <;>
    intro a ha <;> exact Finset.mem_biUnion.mpr ⟨p,hp,ha⟩

end DenseCyclicSums
