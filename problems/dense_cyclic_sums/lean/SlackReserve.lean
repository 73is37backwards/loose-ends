module
public import problems.dense_cyclic_sums.lean.ReserveExistence
public import problems.dense_cyclic_sums.lean.ReserveAugment
public import problems.dense_cyclic_sums.lean.PoolProduct

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [DecidableEq C]

/-- Slack regime, using the near-perfect theorem on the actual residual
instance. The pool and reserve use explicitly controlled fractions of n,
so the residual hypotheses are all verified. -/
theorem slack_matching_with_parameters (I : DenseInstance G C)
    (hZ : I.Z=univ) (hb : I.X.card=I.Y.card)
    {ε δ p t ξ : ℝ} (hε : 0<ε)
    (hs : (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card)
    (hy : (I.Y.card:ℝ)≤(1-δ)*(Fintype.card G:ℝ))
    (hp : 0<p) (hp4 : p≤1/4) (ht : 0<t) (htp : t≤p^2/96)
    (hsupport : t≤ε/2) (hout : 2*p+t≤ε/4) (hslack : 2*p≤δ)
    (hξ : 5*ξ≤p^2*t/256)
    (hn : 48≤Fintype.card G)
    (htail : (Fintype.card G:ℝ)^2*Real.exp (-(p^4*(Fintype.card G:ℝ)/1152))<1/2)
    (hnlarge : 2≤t*(Fintype.card G:ℝ))
    (hcube : 6<(p^2*t/256)^3*(Fintype.card G:ℝ))
    (hprob : McDiarmidFinite G p)
    (hne : ∀ J : DenseInstance G C,
      J.X.card=J.Y.card → J.Y.card≤J.Z.card →
      (1/2+ε/2)*(Fintype.card G:ℝ)≤J.support.card →
      (1-ε/4)*(Fintype.card G:ℝ)≤J.Z.card →
      ∃ M : Finset (Edge G C), M⊆J.edges ∧ IsMatching M ∧
        (J.X.card:ℝ)-ξ*(Fintype.card G:ℝ)≤M.card) :
    ∃ M : Finset (Edge G C), M⊆I.edges ∧ IsMatching M ∧ M.card=I.X.card := by
  let n : ℝ := Fintype.card G
  have hnpos : 0<n := by
    change 0<(Fintype.card G:ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hS : n/2≤I.support.card := by
    change (1/2+ε)*n≤I.support.card at hs
    nlinarith
  have hY : n/2≤I.Y.card := by
    have H : I.support.card≤I.Y.card := by
      rw [←hb]
      exact Finset.card_image_le
    exact hS.trans (by exact_mod_cast H)
  obtain ⟨P,hP⟩ := exists_pool (BernoulliInputs.of_mcDiarmid p hprob) hp hp4
    I.support I.Y hS hY hn htail
  obtain ⟨R,hR,hr,hgood⟩ := exists_reserve hp (by linarith) ht htp hP hnlarge hcube
  obtain ⟨B,hB,hmB,hBcard,hl,hBpool,hgoodB⟩ := exists_reserve_lift I P hZ R hR
  let J := (I.residual B).removeParts ∅ ∅ P
  have hBup : (B.card:ℝ)≤t*n := by
    rw [hBcard,hr]
    exact Nat.floor_le (by positivity)
  have hJX : J.X.card=I.X.card-B.card := by
    change ((I.residual B).X\∅).card=_
    simpa using I.residual_cardX hB hmB
  have hJY : J.Y.card=I.Y.card-B.card := by
    change ((I.residual B).Y\∅).card=_
    simpa using I.residual_cardY hB hmB
  have hBJ : B.card≤I.X.card := by
    rw [←hmB.card_coveredX]
    exact Finset.card_le_card (coveredX_subset hB)
  have hBz : B.card≤I.Z.card := by
    rw [←hmB.card_coveredZ]
    exact Finset.card_le_card (coveredZ_subset hB)
  have hJB : J.X.card=J.Y.card := by rw [hJX,hJY,hb]
  have hJXr : (J.X.card:ℝ)+(B.card:ℝ)=I.X.card := by
    exact_mod_cast (show J.X.card+B.card=I.X.card by omega)
  have hJYr : (J.Y.card:ℝ)+(B.card:ℝ)=I.Y.card := by
    exact_mod_cast (show J.Y.card+B.card=I.Y.card by omega)
  have hJZloss : Fintype.card G≤J.Z.card+B.card+P.card := by
    have h1 := I.residual_cardZ hB hmB
    have h2 := Finset.card_sdiff_add_card_inter (I.residual B).Z P
    have h3 := Finset.card_le_card (Finset.inter_subset_right
      (s₁:=(I.residual B).Z) (s₂:=P))
    change (I.residual B).Z.card=I.Z.card-B.card at h1
    have h4 : I.Z.card=Fintype.card G := by simp [hZ]
    change J.Z.card+((I.residual B).Z∩P).card=(I.residual B).Z.card at h2
    omega
  have hJZr : n≤(J.Z.card:ℝ)+B.card+P.card := by
    dsimp [n]
    exact_mod_cast hJZloss
  have hpup := hP.size
  change (P.card:ℝ)≤2*p*n at hpup
  have hJYZ : J.Y.card≤J.Z.card := by
    have hcap : (J.Y.card:ℝ)≤J.Z.card := by
      change (I.Y.card:ℝ)≤(1-δ)*n at hy
      have hh := mul_le_mul_of_nonneg_right hslack hnpos.le
      linarith
    exact_mod_cast hcap
  have hJZ : (1-ε/4)*n≤J.Z.card := by
    have hh := mul_le_mul_of_nonneg_right hout hnpos.le
    linarith
  have hJSloss : I.support.card≤J.support.card+B.card := by
    have h := I.support_removeParts_lower (coveredX B) (coveredY B) (coveredZ B)
    have hE : J.support=(I.residual B).support := by
      simp [J,DenseInstance.removeParts,DenseInstance.support]
    rw [hE,←hmB.card_coveredX]
    exact h
  have hJSr : (I.support.card:ℝ)≤J.support.card+B.card := by exact_mod_cast hJSloss
  have hJS : (1/2+ε/2)*n≤J.support.card := by
    have hh := mul_le_mul_of_nonneg_right hsupport hnpos.le
    linarith
  obtain ⟨N,hN,hmN,hNcard⟩ := hne J hJB hJYZ hJS hJZ
  have hNres : N⊆(I.residual B).edges :=
    hN.trans ((I.residual B).removeParts_edges_subset ∅ ∅ P)
  obtain ⟨hM,hm,hMcard⟩ := matching_union_residual hB hmB hNres hmN
  let M := B∪N
  have hMout : ∀ e∈M,e.2.2∉P := by
    intro e he
    rcases Finset.mem_union.mp he with heB|heN
    · exact hBpool e heB
    · have h := (J.mem_edges e).1 (hN heN)
      exact (Finset.mem_sdiff.mp h.2.2.1).2
  have hMle : M.card≤I.X.card := by
    rw [←hm.card_coveredX]
    exact Finset.card_le_card (coveredX_subset hM)
  have hdef : ((I.X.card-M.card:ℕ):ℝ)≤ξ*n := by
    rw [Nat.cast_sub hMle]
    have hMr : (M.card:ℝ)=B.card+N.card := by exact_mod_cast hMcard
    change (J.X.card:ℝ)-ξ*n≤N.card at hNcard
    linarith
  have hquota : ∀ x y, 5*(I.X.card-M.card)≤(goodReserveEdges I P B x y).card := by
    intro x y
    have h1 : (p^2*t/256)*n < ((R∩poolGood P I.support I.Y x y).card:ℝ) := hgood x y
    have h2 : ((R∩poolGood P I.support I.Y x y).card:ℝ)≤
        ((goodReserveEdges I P B x y).card:ℝ) := by exact_mod_cast hgoodB x y
    have h3 := mul_le_mul_of_nonneg_right hξ hnpos.le
    have h4 : (5:ℝ)*((I.X.card-M.card:ℕ):ℝ)≤((goodReserveEdges I P B x y).card:ℝ) := by
      linarith
    exact_mod_cast h4
  exact augment_from_reserve I hb P (by simp [hZ]) M B hM hm (Finset.subset_union_left) hl hMout hquota

end DenseCyclicSums
