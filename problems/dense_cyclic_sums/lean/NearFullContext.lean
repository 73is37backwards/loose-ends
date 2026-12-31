module

public import problems.dense_cyclic_sums.lean.SourceMarkedFromBudget
public import problems.dense_cyclic_sums.lean.PreparedRetained
public import problems.dense_cyclic_sums.lean.PreparedAbsorber
public import problems.dense_cyclic_sums.lean.NearFullConstruction

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C] [AddCommGroup G]

/-- The actual, fixed near-full core and marked/template data for one input
instance. Only the local absorber choices depending on an external piece
remain to be made after this has been fixed. -/
structure NearfullContext (I : DenseInstance G C) {ε α : ℝ} {ellMin mMin : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T (Fintype.card G) mMin)
    (P : SourcePartnerData I.support I.Y (I.Z.image Neg.neg) T.ell ε) where
  representative : G→C
  repValid : ∀ a∈I.support, representative a∈I.X ∧ I.label (representative a)=a
  core : NearfullCoreCards ε I.support I.Y (I.Z.image Neg.neg)
  catalogue : SourceMarkedCatalogue I.support I.Y (I.Z.image Neg.neg) P.param ε T.β U.D U.q nearfullLocalSize
  template : PreparedTemplate I.support I.Y (I.Z.image Neg.neg) P.param catalogue.ω U.m

omit [Fintype C] [DecidableEq C] in
/-- Construct the context from the concrete sequence and source partner data.
The core representative map is injective on the label support, but no such
injectivity is assumed of the original indexed sequence. -/
theorem prepare_nearfull_context (I : DenseInstance G C) {ε α : ℝ} {ellMin mMin : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T (Fintype.card G) mMin)
    (P : SourcePartnerData I.support I.Y (I.Z.image Neg.neg) T.ell ε)
    (hε : 0<ε) (hεsmall : ε≤1/100)
    (hx : (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card)
    (hy : (1-ε/100)*(Fintype.card G:ℝ)≤I.Y.card)
    (hz : (1-ε/100)*(Fintype.card G:ℝ)≤I.Z.card)
    (hTemplate : ∀ A B FA FB : Finset (SignedPairId G),
      A.card=7*U.m → B.card=7*U.m → FA⊆A → FB⊆B → FA.card=2*U.m → FB.card=2*U.m →
      ∃ E, RobustBipartiteTemplate A B FA FB U.m E) :
    Nonempty (NearfullContext I U P) := by
  classical
  have hpos : (0:ℝ)<I.support.card := by
    apply lt_of_lt_of_le _ hx
    exact mul_pos (by linarith) (by exact_mod_cast U.n_pos)
  have hX : I.X.Nonempty := by
    have hs : 0<I.support.card := by exact_mod_cast hpos
    have hcard : I.support.card≤I.X.card := card_image_le
    exact card_pos.mp (hs.trans_le hcard)
  obtain ⟨x,hxmem⟩ := hX
  let _ : Nonempty C := ⟨x⟩
  let f := chooseRepresentative I
  have hf (a : G) (ha : a∈I.support) : f a∈I.X ∧ I.label (f a)=a := chooseRepresentative_spec I ha
  have hZ : (1-ε/100)*(Fintype.card G:ℝ)≤(I.Z.image Neg.neg).card := by
    rw [card_image_of_injective _ neg_injective]
    exact hz
  have hcore := nearfullCoreCards_of_dense (δ:=ε/100) le_rfl hx hy hZ
  obtain ⟨cat⟩ := nearfull_marked_catalogue U P hε hεsmall hcore
  obtain ⟨prep⟩ := prepare_template_from_budget U P cat.ω cat.retained hTemplate
  exact ⟨⟨f,hf,hcore,cat,prep⟩⟩

end DenseCyclicSums
