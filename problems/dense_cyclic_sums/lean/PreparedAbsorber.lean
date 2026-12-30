module

public import problems.dense_cyclic_sums.lean.PreparedTemplate
public import problems.dense_cyclic_sums.lean.TemplatePrebuild
public import problems.dense_cyclic_sums.lean.NearFullDensity

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {G C : Type} [Fintype G] [DecidableEq G] [DecidableEq C] [AddCommGroup G]

/-- The actual finite template completion. Its two local hypotheses are
proved by the raw and marked two-phase constructions: arbitrary-ban local
absorbers for pieces of size two, and absorption by a balanced selection of
already marked partner pairs. This lemma installs all template edge absorbers
and derives universal absorption and its size from them. -/
theorem absorber_from_prepared (I : DenseInstance G C) (f : G→C)
    {ε α : ℝ} {ellMin mMin : ℕ} {T : NearfullConstants ε α ellMin}
    (U : NearfullSizes T (Fintype.card G) mMin)
    {param : Fin T.ell→G×G} {ω : Marking (PartnerVertex G) (Fin T.ell)}
    (P : PreparedTemplate I.support I.Y (I.Z.image Neg.neg) param ω U.m)
    (hf : ∀ x∈I.support, f x∈I.X ∧ I.label (f x)=x)
    (hret : ∀ i j, ((retainedPairs ω i (signedPartnerPairs I.support I.Y (I.Z.image Neg.neg)
      (param i).1 (param i).2 j)).card:ℝ)≤T.β*(Fintype.card G:ℝ))
    (hLocal : ∀ S : AbsPiece G C, S.sub (instancePiece I) → S.x.card=2 → S.y.card=2 → S.z.card=2 →
      pieceCharge I S=0 → ∀ ban : AbsPiece G C, templateVertexCount ban≤U.D →
      ∃ R : AbsPiece G C, R.disj ban ∧ AbsorbsPiece I R S ∧ templateVertexCount R≤10*nearfullLocalSize)
    (hMarked : ∀ S : AbsPiece G C, S.sub (instancePiece I) → S.x.card=S.y.card → S.x.card=S.z.card →
      pieceCharge I S=0 → (S.x.card:ℝ)≤T.ξ*(Fintype.card G:ℝ) →
      (pieceUnion P.allPairs (signedTemplatePair f)).disj S →
      ∃ D : (Fin T.ell×Fin 3)→Finset (SignedPairId G),
        (∀ ij, D ij⊆retainedPairs ω ij.1 (signedPartnerPairs I.support I.Y (I.Z.image Neg.neg)
          (param ij.1).1 (param ij.1).2 ij.2)) ∧
        (∀ i, (D (i,0)).card=(D (i,1)).card) ∧ (∀ i, (D (i,0)).card=(D (i,2)).card) ∧
        AbsorbsPiece I (pieceUnion (signedTemplateAll D) (signedTemplatePair f)) S) :
    ∃ A,UniversalAbsorber I A α T.ξ := by
  classical
  have hbudgetD : 42*T.ell*U.m+70*nearfullLocalSize*T.ell*U.m*256^2≤U.D := by
    rw [U.threshold_floor]
    exact (Nat.le_floor_iff (mul_nonneg T.κ_pos.le (Nat.cast_nonneg _))).mpr U.m_template
  have hneg : (I.Z.image Neg.neg).image Neg.neg⊆I.Z := by simp [Finset.image_image]
  have hlocal (e : Edge (SignedPairId G) (SignedPairId G)) (he : e∈P.edges) (ban : AbsPiece G C)
      (hb : templateVertexCount ban≤U.D) :
      ∃ R : AbsPiece G C, R.disj ban ∧
        AbsorbsPiece I R (pieceUnion (templateEdgePairs e) (signedTemplatePair f)) ∧
        templateVertexCount R≤10*nearfullLocalSize := by
    have H := signedTemplateEdge_balanced I f P.validPairs P.disj hf Subset.rfl hneg he
    exact hLocal _ H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2 ban hb
  obtain ⟨R,hRP,hRR,hAbs,hRsize⟩ := prebuild_template_absorbers I P.allPairs P.edges
    (signedTemplatePair f) (10*nearfullLocalSize) U.D hlocal
    (P.prebuild_budget f nearfullLocalSize U.D hbudgetD)
  let A := (pieceUnion P.edges R).cup (pieceUnion P.allPairs (signedTemplatePair f))
  have hsize : templateVertexCount A≤42*T.ell*U.m+70*nearfullLocalSize*T.ell*U.m*256^2 :=
    template_absorber_size P.allPairs P.edges (signedTemplatePair f) R T.ell U.m nearfullLocalSize
      P.allPairs_card P.edges_card (fun p _=>signedTemplatePair_size f p) hRsize
  have hsmall : (A.x.card:ℝ)≤α*(Fintype.card G:ℝ) := by
    have hs : A.x.card≤templateVertexCount A := by unfold templateVertexCount; omega
    have hh : (A.x.card:ℝ)≤((42*T.ell*U.m+70*nearfullLocalSize*T.ell*U.m*256^2:ℕ):ℝ) :=
      by exact_mod_cast hs.trans hsize
    have hκ : T.κ≤α := by linarith [T.κ_alpha,T.κ_pos]
    exact (hh.trans U.m_template).trans (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _))
  have hPP : ∀ a∈P.allPairs,∀ b∈P.allPairs,a≠b→(signedTemplatePair f a).disj (signedTemplatePair f b) :=
    fun a ha b hb hne => signedTemplatePair_disjoint I f P.validPairs P.disj (fun x hx=>(hf x hx).2) ha hb hne
  have hComplete (S : AbsPiece G C) (hs : S.sub (instancePiece I)) (hd : A.disj S)
      (hxy : S.x.card=S.y.card) (hxz : S.x.card=S.z.card) (hcharge : pieceCharge I S=0)
      (ht : (S.x.card:ℝ)≤T.ξ*(Fintype.card G:ℝ)) : AbsorbsPiece I A S := by
    have hd' : (pieceUnion P.allPairs (signedTemplatePair f)).disj S := by
      refine ⟨hd.1.mono_left ?_,hd.2.1.mono_left ?_,hd.2.2.mono_left ?_⟩ <;>
        exact Finset.subset_union_right
    obtain ⟨D,hD,hDx,hDy,hU⟩ := hMarked S hs hxy hxz hcharge ht hd'
    have hDm (i : Fin T.ell) : (D (i,0)).card≤U.m := by
      apply (Finset.card_le_card (hD (i,0))).trans
      exact_mod_cast (hret i 0).trans U.m_lo
    exact signedTemplate_complete_absorber I f P.Q P.flex D P.E P.F U.m R S
      P.disj P.robustE P.robustF (fun ij => (P.extend ij).2.1)
      (fun ij => (hD ij).trans (P.retained_flexible ij)) hDx hDy hDm hPP hRR hRP hAbs hU hd
  have hEmpty : AbsorbsPiece I A (AbsPiece.empty : AbsPiece G C) := by
    apply hComplete
    · simp [AbsPiece.sub,AbsPiece.empty]
    · simp [AbsPiece.disj,AbsPiece.empty]
    · rfl
    · rfl
    · simp [pieceCharge,AbsPiece.empty,DenseInstance.charge]
    · simp [AbsPiece.empty]
      exact mul_nonneg T.ξ_pos.le (Nat.cast_nonneg _)
  exact ⟨A,hEmpty.2.1,hsmall,hComplete⟩

end DenseCyclicSums
