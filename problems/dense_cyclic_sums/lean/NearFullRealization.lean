module

public import problems.dense_cyclic_sums.lean.NearFullContext
public import problems.dense_cyclic_sums.lean.RawTemplateLocal

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

/-- The selected marked pieces depend on the residual external triple, while
the entire concrete marked catalogue remains fixed. This interface is proved
by the actual two-phase marked selection, including its empty-piece case. -/
def MarkedBudgetCompletion : Prop :=
  ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
    [AddCommGroup G] {ε α : ℝ} {ellMin mMin : ℕ}
    (I : DenseInstance G C) {T : NearfullConstants ε α ellMin}
    (U : NearfullSizes T (Fintype.card G) mMin)
    (P : SourcePartnerData I.support I.Y (I.Z.image Neg.neg) T.ell ε)
    (Ctx : NearfullContext I U P) (S : AbsPiece G C),
    S.sub (instancePiece I) → S.x.card=S.y.card → S.x.card=S.z.card → pieceCharge I S=0 →
    (S.x.card:ℝ)≤T.ξ*(Fintype.card G:ℝ) →
    Disjoint (tagPiece S) ((occupiedPairs (fun ij : Fin T.ell×Fin 3 => retainedPairs Ctx.catalogue.ω ij.1
      (signedPartnerPairs I.support I.Y (I.Z.image Neg.neg) (P.param ij.1).1 (P.param ij.1).2 ij.2))).image
      (liftPartnerVertex Ctx.representative)) →
    ∃ D : (Fin T.ell×Fin 3)→Finset (SignedPairId G),
      (∀ ij, D ij⊆retainedPairs Ctx.catalogue.ω ij.1 (signedPartnerPairs I.support I.Y (I.Z.image Neg.neg)
        (P.param ij.1).1 (P.param ij.1).2 ij.2)) ∧
      (∀ i, (D (i,0)).card=(D (i,1)).card) ∧ (∀ i, (D (i,0)).card=(D (i,2)).card) ∧
      AbsorbsPiece I (pieceUnion (signedTemplateAll D) (signedTemplatePair Ctx.representative)) S

/-- All other ingredients of the finite near-full construction, including
independent larger raw local families for the arbitrary template bans, are
now explicit. The marked callback is the final local selection step. -/
theorem budgetedNearfullConstruction_of_marked (marked : MarkedBudgetCompletion) :
    BudgetedNearfullConstruction := by
  intro G C _ _ _ _ _ ε α ellMin mMin I T U hε hεsmall hα hαsmall hc hlarge hXY hXZ hx hy hz P hTemplate
  obtain ⟨Ctx⟩ := prepare_nearfull_context I U P hε hεsmall hx hy hz (@hTemplate (SignedPairId G) _)
  apply absorber_from_prepared I Ctx.representative U Ctx.template Ctx.repValid Ctx.catalogue.retained
  · intro S hS hX hY hZ hcharge ban hban
    exact raw_template_local_absorber_budget U hlarge I Ctx.representative Ctx.repValid S ban
      hS hX hY hZ hcharge hε hεsmall Ctx.core hban
  · intro S hS hXY hXZ hcharge hsize hdisj
    exact marked I U P Ctx S hS hXY hXZ hcharge hsize
      (Ctx.template.retained_actual_disjoint Ctx.representative S hdisj)

/-- Uniform near-full absorber once the last actual marked selection lemma
has been supplied. All other construction and density steps are proved. -/
theorem uniform_nearfull_from_marked (partner : SourcePartnerLemma)
    (templates : UniformMontgomeryTemplateInputs.{0}) (marked : MarkedBudgetCompletion)
    (ε α : ℝ) (hε : 0<ε) (hα : 0<α) : UniformNearfullAbsorption ε α :=
  uniform_nearfull_of_budgeted partner templates (budgetedNearfullConstruction_of_marked marked) ε α hε hα

end DenseCyclicSums
