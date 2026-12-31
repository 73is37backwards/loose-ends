module

public import problems.dense_cyclic_sums.lean.NearFullBudget
public import problems.dense_cyclic_sums.lean.MainAssembly
public import problems.dense_cyclic_sums.lean.PartnerBadBudget

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

/-- The finite construction interface to the uniform parameter-selection
argument. The final theorem must discharge it by the explicit signed-core,
marking, two-phase and template constructions. -/
def BudgetedNearfullConstruction : Prop :=
  ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
    [AddCommGroup G] {ε α : ℝ} {ellMin mMin : ℕ}
    (I : DenseInstance G C) (T : NearfullConstants ε α ellMin)
    (U : NearfullSizes T (Fintype.card G) mMin),
    0<ε → ε≤1/100 → 0<α → α≤1/100 → Fintype.card C≤Fintype.card G →
    1000000*(nearfullLocalSize:ℝ)≤ε*(Fintype.card G:ℝ) →
    I.X.card=I.Y.card → I.X.card=I.Z.card →
    (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card →
    (1-ε/100)*(Fintype.card G:ℝ)≤I.Y.card → (1-ε/100)*(Fintype.card G:ℝ)≤I.Z.card →
    SourcePartnerData I.support I.Y (I.Z.image Neg.neg) T.ell ε →
    (∀ {P : Type} [DecidableEq P], ∀ A B FA FB : Finset P,
      A.card=7*U.m → B.card=7*U.m → FA⊆A → FB⊆B → FA.card=2*U.m → FB.card=2*U.m →
      ∃ E, RobustBipartiteTemplate A B FA FB U.m E) →
    ∃ A,UniversalAbsorber I A α T.ξ

/-- Uniformity in the group and the sequence is obtained by fixing all
parameters (including the published template threshold) before taking n large. -/
theorem uniform_nearfull_from_budgeted (partner : SourcePartnerLemma)
    (templates : UniformMontgomeryTemplateInputs.{0}) (build : BudgetedNearfullConstruction)
    (ε α : ℝ) (hε : 0<ε) (hεsmall : ε≤1/100) (hα : 0<α) (hαsmall : α≤1/100) :
    UniformNearfullAbsorption ε α := by
  obtain ⟨ellMin,hpartner⟩ := partner ε hε (by linarith)
  obtain ⟨mMin,hmMin,hTemplate⟩ := templates
  obtain ⟨T⟩ := choose_nearfull_constants ε α hε hα ellMin
  obtain ⟨NP,hP⟩ := hpartner T.ell T.ell_ge
  obtain ⟨N,hN⟩ := choose_nearfull_sizes hε T mMin
  obtain ⟨NB,hNB⟩ := exists_nat_gt (1000000*(nearfullLocalSize:ℝ)/ε)
  refine ⟨ε/100,T.ξ,by positivity,T.ξ_pos,max NB (max N NP),?_⟩
  intro G C _ _ _ _ _ I hn hc hXY hXZ hx hy hz
  have hnN : max N NP≤Fintype.card G := (le_max_right _ _).trans hn
  have hlarge : 1000000*(nearfullLocalSize:ℝ)≤ε*(Fintype.card G:ℝ) := by
    have hb : (NB:ℝ)≤Fintype.card G := by exact_mod_cast (le_max_left NB (max N NP)).trans hn
    have hb' := (div_lt_iff₀ hε).mp (hNB.trans_le hb)
    linarith
  obtain ⟨U⟩ := hN (Fintype.card G) ((le_max_left _ _).trans hnN)
  have hzcard : (I.Z.image Neg.neg).card=I.Z.card := card_image_of_injective _ neg_injective
  have hmargin : 1/2+ε≤1-ε/100 := by linarith
  have hY : (1/2+ε)*(Fintype.card G:ℝ)≤I.Y.card :=
    (mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg _)).trans hy
  have hZ : (1/2+ε)*(Fintype.card G:ℝ)≤(I.Z.image Neg.neg).card := by
    rw [hzcard]
    exact (mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg _)).trans hz
  obtain ⟨P⟩ := hP I.support I.Y (I.Z.image Neg.neg) ((le_max_right _ _).trans hnN) hx hY hZ
  exact build I T U hε hεsmall hα hαsmall hc hlarge hXY hXZ hx hy hz P
    (fun {J} _ A B FA FB hA hB hFA hFB hFAs hFBs =>
      hTemplate U.m U.m_min A B FA FB hA hB hFA hFB hFAs hFBs)

/-- Reducing the small fixed parameter ranges is harmless, as checked by
monotonicity of the actual absorber statement. -/
theorem uniform_nearfull_of_budgeted (partner : SourcePartnerLemma)
    (templates : UniformMontgomeryTemplateInputs.{0}) (build : BudgetedNearfullConstruction)
    (ε α : ℝ) (hε : 0<ε) (hα : 0<α) : UniformNearfullAbsorption ε α :=
  uniform_absorption_of_small_parameters (uniform_nearfull_from_budgeted partner templates build) hε hα

end DenseCyclicSums
