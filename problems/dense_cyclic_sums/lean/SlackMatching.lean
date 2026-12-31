module
public import problems.dense_cyclic_sums.lean.SlackReserve
public import problems.dense_cyclic_sums.lean.NearPerfectInterface

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

/-- Bounded differences for arbitrary finite Bernoulli products. This
ordinary probability theorem is the only external probability input here. -/
def GlobalMcDiarmid : Prop :=
  ∀ {G : Type} [Fintype G] [DecidableEq G] (p : ℝ), 0<p → p≤1 →
    McDiarmidFinite G p

/-- Uniform completion whenever there is a positive linear slack in the
unrestricted output set. All thresholds follow from fixed positive parameters. -/
theorem slack_matching (hprob : GlobalMcDiarmid)
    (hNear : ∀ ε ξ : ℝ, 0<ε → 0<ξ → NearPerfectDensity ε ξ)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ∃ K : ℕ, ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
      [AddCommGroup G] (I : DenseInstance G C), K≤Fintype.card G →
      Fintype.card C≤Fintype.card G → I.Z=univ → I.X.card=I.Y.card →
      (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card →
      (I.Y.card:ℝ)≤(1-δ)*(Fintype.card G:ℝ) →
      ∃ M : Finset (Edge G C), M⊆I.edges ∧ IsMatching M ∧ M.card=I.X.card := by
  let p : ℝ := min (ε/16) (min (δ/4) (1/4))
  let t : ℝ := p^2/1000
  let ξ : ℝ := p^2*t/2560
  let c : ℝ := p^2*t/256
  have hp : 0<p := by
    dsimp [p]
    positivity
  have hp4 : p≤1/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hpe : p≤ε/16 := min_le_left _ _
  have hpd : p≤δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ht : 0<t := by dsimp [t]; positivity
  have htp : t≤p^2/96 := by dsimp [t]; nlinarith
  have htt : t≤p := by dsimp [t]; nlinarith
  have hsupport : t≤ε/2 := by linarith
  have hout : 2*p+t≤ε/4 := by linarith
  have hslack : 2*p≤δ := by linarith
  have hξ : 0<ξ := by dsimp [ξ]; positivity
  have hξ5 : 5*ξ≤p^2*t/256 := by
    dsimp [ξ]
    have hh : 0<p^2*t := by positivity
    linarith
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨N,hN⟩ := hNear (ε/2) ξ (by positivity) hξ
  obtain ⟨N₁,h48,hN₁⟩ := pool_threshold p hp
  obtain ⟨N₂,hN₂⟩ := exists_nat_gt (max (2/t) (6/c^3))
  refine ⟨max N (max N₁ N₂),?_⟩
  intro G C _ _ _ _ _ I hK hC hZ hb hs hy
  let n : ℝ := Fintype.card G
  have hn : N≤Fintype.card G := (le_max_left _ _).trans hK
  have hn₁ : N₁≤Fintype.card G := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hn₂ : N₂≤Fintype.card G := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  have hn₂r : (N₂:ℝ)≤n := by dsimp [n]; exact_mod_cast hn₂
  have htN : 2/t<n := ((le_max_left _ _).trans_lt hN₂).trans_le hn₂r
  have hcN : 6/c^3<n := ((le_max_right _ _).trans_lt hN₂).trans_le hn₂r
  have htlarge : 2≤t*n := by
    have H := (div_lt_iff₀ ht).mp htN
    linarith
  have hcube : 6<c^3*n := by
    have H := (div_lt_iff₀ (show 0<c^3 by positivity)).mp hcN
    linarith
  apply slack_matching_with_parameters I hZ hb hε hs hy hp hp4 ht htp hsupport hout
    hslack hξ5 (h48.trans hn₁) (hN₁ _ hn₁) htlarge hcube (hprob p hp (by linarith))
  intro J hJB hJYZ hJS hJZ
  exact hN J hn hC hJB hJYZ hJS (by convert hJZ using 1; ring_nf)

end DenseCyclicSums
