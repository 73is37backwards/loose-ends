module
public import problems.dense_cyclic_sums.lean.NearFullFinish
public import problems.dense_cyclic_sums.lean.NearPerfectInterface

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C] [AddCommGroup G]

/-- The properties used from the explicit near-full absorber construction. -/
structure UniversalAbsorber (I : DenseInstance G C) (A : AbsPiece G C) (α ξ : ℝ) : Prop where
  perfect : ∃ M, PerfectOn I A M
  small : (A.x.card:ℝ)≤α*(Fintype.card G:ℝ)
  absorbs : ∀ S : AbsPiece G C, S.sub (instancePiece I) → A.disj S →
    S.x.card=S.y.card → S.x.card=S.z.card → pieceCharge I S=0 →
    (S.x.card:ℝ)≤ξ*(Fintype.card G:ℝ) → AbsorbsPiece I A S

/-- Once a small universal absorber is constructed, the uniform near-perfect
lemma applies to its complement. All losses of support, output size and charge
are checked here, including when occurrence labels repeat. -/
theorem nearfull_of_absorber {ε α δ ξ : ℝ} (_hε : 0<ε)
    (ha : α≤ε/2) (had : α+δ≤ε/4)
    (hNear : NearPerfectDensity (ε/2) ξ) :
    ∃ N : ℕ, ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
    [AddCommGroup G] (I : DenseInstance G C),
    N≤Fintype.card G → Fintype.card C≤Fintype.card G →
    I.X.card=I.Y.card → I.X.card=I.Z.card → I.charge=0 →
    (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card →
    (1-δ)*(Fintype.card G:ℝ)≤I.Z.card →
    (∃ A,UniversalAbsorber I A α ξ) →
    ∃ M,M⊆I.edges ∧ IsMatching M ∧ M.card=I.X.card := by
  obtain ⟨N,hN⟩ := hNear
  refine ⟨N,?_⟩
  intro G C _ _ _ _ _ I hn hc hXY hXZ hcharge hs hz hA
  obtain ⟨A,hA⟩ := hA
  obtain ⟨MA,hMA⟩ := hA.perfect
  let J := I.removeParts A.x A.y A.z
  have hJ : J=I.residual MA := by
    obtain ⟨_,_,hp⟩ := hMA
    dsimp [J,DenseInstance.residual]
    rw [←hp]
    rfl
  have hJxy : J.X.card=J.Y.card := by
    rw [hJ,I.residual_cardX hMA.1 hMA.2.1,I.residual_cardY hMA.1 hMA.2.1,hXY]
  have hJxz : J.X.card=J.Z.card := by
    rw [hJ,I.residual_cardX hMA.1 hMA.2.1,I.residual_cardZ hMA.1 hMA.2.1,hXZ]
  have hJyz : J.Y.card≤J.Z.card := by omega
  have hnR : 0≤(Fintype.card G:ℝ) := by positivity
  have hJs : (1/2+ε/2)*(Fintype.card G:ℝ)≤J.support.card := by
    have hl := I.support_removeParts_lower A.x A.y A.z
    have hlR : (I.support.card:ℝ)≤(J.support.card:ℝ)+A.x.card := by exact_mod_cast hl
    nlinarith [mul_le_mul_of_nonneg_right ha hnR,hA.small]
  have hJz : (1-(ε/2)/2)*(Fintype.card G:ℝ)≤J.Z.card := by
    have hMAle : MA.card≤I.Z.card := by
      rw [← hMA.2.1.card_coveredZ]
      exact Finset.card_le_card (coveredZ_subset hMA.1)
    rw [hJ,I.residual_cardZ hMA.1 hMA.2.1,Nat.cast_sub hMAle]
    have he := (perfect_piece_card hMA).1
    have hsmall := hA.small
    rw [he] at hsmall
    nlinarith [mul_le_mul_of_nonneg_right had hnR]
  obtain ⟨M,hM,hm,hsize⟩ := hN J hn hc hJxy hJyz hJs hJz
  exact finish_nearfull I A hXY hXZ hcharge ξ (Fintype.card G) hA.perfect hA.absorbs M hM hm (by change (J.X.card:ℝ)-M.card≤ξ*(Fintype.card G:ℝ); linarith)

end DenseCyclicSums
