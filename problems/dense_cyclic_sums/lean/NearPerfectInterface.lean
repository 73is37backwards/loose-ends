module
public import problems.dense_cyclic_sums.lean.DensityFractional

@[expose] public section

noncomputable section

namespace DenseCyclicSums

/-- Uniform density-to-near-perfect statement shared by the two completion
regimes. It is proved by the rounding and fractional-cover developments. -/
def NearPerfectDensity (ε ξ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
    [AddCommGroup G] (I : DenseInstance G C),
    N≤Fintype.card G → Fintype.card C≤Fintype.card G →
    I.X.card=I.Y.card → I.Y.card≤I.Z.card →
    (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card →
    (1-ε/2)*(Fintype.card G:ℝ)≤I.Z.card →
    ∃ M, M⊆I.edges ∧ IsMatching M ∧ (I.X.card:ℝ)-ξ*(Fintype.card G:ℝ)≤M.card

/-- General finite matching-cover LP duality, instantiated for arbitrary cyclic
sum instances. This is the ordinary finite LP theorem, not a density claim. -/
def GlobalFractionalDuality : Prop :=
  ∀ {G C : Type} [Fintype G] [DecidableEq G] [DecidableEq C] [AddCommGroup G],
    FractionalDuality (G:=G) (C:=C)

/-- The uniform abstract output guaranteed by the rounding theorem. -/
def UniformRounding (Cbound ξ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
    [AddCommGroup G] (I : DenseInstance G C) (w : Edge G C→ℝ),
    N≤Fintype.card G → Fintype.card C≤Fintype.card G → IsFractionalMatching I.edges w →
    (∀ e,w e≤Cbound/(Fintype.card G:ℝ)) →
    ∃ M, M⊆I.edges ∧ IsMatching M ∧ totalWeight I.edges w-ξ*(Fintype.card G:ℝ)≤M.card

theorem nearPerfectDensity_of_rounding (LP : GlobalFractionalDuality) {ε ξ : ℝ}
    (hε : 0<ε) (R : UniformRounding (4/ε+1) ξ) : NearPerfectDensity ε ξ := by
  obtain ⟨N,hN⟩ := R
  refine ⟨N,?_⟩
  intro G C _ _ _ _ _ I hn hc hXY hYZ hs hz
  obtain ⟨w,hw,ht,hcap⟩ := density_fractional I LP hε hXY hYZ hs hz
  obtain ⟨M,hM,hm,hsize⟩ := hN I w hn hc hw hcap
  rw [ht] at hsize
  exact ⟨M,hM,hm,hsize⟩

end DenseCyclicSums
