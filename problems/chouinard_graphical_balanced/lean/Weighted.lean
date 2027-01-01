module
public import problems.chouinard_graphical_balanced.lean.Up
@[expose] public section
open Finset
namespace Chouinard.Sharp
variable {α : Type*} [DecidableEq α]

def lower (q : ℕ) (R : Finset α) : Finset (Finset α) :=
  R.powerset.filter fun T => 2 ≤ T.card ∧ T.card+2 ≤ q

noncomputable def lowerWeight (q : ℕ) (x : Finset α → ℝ) (H : Finset α) : ℝ :=
  ∑ T ∈ lower q H, x T / (q - T.card : ℕ)

/-- Every lower subset T lies in q−|T| subsets H of size q−1. -/
theorem weighted_up (q : ℕ) (hq : 3 ≤ q) (R : Finset α) (hR : R.card=q)
    (x : Finset α → ℝ) :
    ∑ H ∈ R.powersetCard (q-1), lowerWeight q x H =
       ∑ T ∈ lower q R, x T := by
  classical
  have hfilter : ∀ H ∈ R.powersetCard (q-1),
      lower q H = (lower q R).filter (· ⊆ H) := by
    intro H hH
    have hHR := (mem_powersetCard.mp hH).1
    ext T
    simp [lower]
    tauto
  unfold lowerWeight
  calc
    _ = ∑ H ∈ R.powersetCard (q-1), ∑ T ∈ lower q R,
        if T ⊆ H then x T / (q - T.card : ℕ) else 0 := by
        apply sum_congr rfl
        intro H hH
        rw [hfilter H hH, sum_filter]
    _ = ∑ T ∈ lower q R, ∑ H ∈ R.powersetCard (q-1),
        if T ⊆ H then x T / (q - T.card : ℕ) else 0 := by rw [sum_comm]
    _ = _ := by
        apply sum_congr rfl
        intro T hT
        obtain ⟨hTR,hT2,hTq⟩ : T⊆R ∧ 2≤T.card ∧ T.card+2≤q := by
          simpa [lower] using hT
        rw [← sum_filter, sum_const,
          card_filter_powersetCard_subset T R (q-1) hTR (by omega), hR]
        have he : q-1-T.card+1=q-T.card := by omega
        have hn : (q-T.card).choose (q-1-T.card)=q-T.card := by
          rw [← he,Nat.choose_succ_self_right]
        rw [hn,nsmul_eq_mul]
        have hne : (↑(q-T.card) : ℝ) ≠ 0 := by exact_mod_cast (show q-T.card ≠ 0 by omega)
        field_simp

/-- If every q-set has the same total lower and (q−1)-level weights,
the value on a (q−1)-set is determined by the lower weighted sum. -/
theorem weighted_determination (q : ℕ) (hq : 3 ≤ q) (U : Finset α)
    (hU : 2*(q-1) < U.card) (x : Finset α → ℝ) (lam : ℝ)
    (hrow : ∀ R ⊆ U, R.card=q →
      (∑ T ∈ lower q R, x T) + (∑ H ∈ R.powersetCard (q-1), x H) = lam) :
    ∀ H ⊆ U, H.card=q-1 → x H = lam / q - lowerWeight q x H := by
  let f (H : Finset α) : ℝ := x H + lowerWeight q x H - lam / q
  have hzero : ∀ R ⊆ U, R.card=(q-1)+1 →
      ∑ H ∈ R.powersetCard (q-1), f H = 0 := by
    intro R hR hc
    have hRc : R.card = q := by omega
    have hsum := hrow R hR hRc
    have hcard : (R.powersetCard (q-1)).card = q := by
      rw [card_powersetCard,hRc]
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
      simp [Nat.choose_succ_self_right]
    simp only [f, sum_sub_distrib, sum_add_distrib, sum_const, hcard,
      nsmul_eq_mul, weighted_up q hq R hRc x]
    have hn : (↑q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [mul_div_cancel₀ _ hn]
    linarith
  intro H hH hc
  have hh := up_injective (q-1) U hU f hzero H hH hc
  dsimp [f] at hh
  linarith

theorem lower_binary (q : ℕ) (hq : 3 ≤ q) (U : Finset α)
    (hU : 2*(q-1) < U.card) (x : Finset α → ℝ)
    (hbin : ∀ H ⊆ U, H.card=q-1 → x H = 0 ∨ x H = 1)
    (hrow : ∀ R ⊆ U, R.card=q →
      (∑ T ∈ lower q R, x T) + (∑ H ∈ R.powersetCard (q-1), x H) = q) :
    ∀ H ⊆ U, H.card=q-1 →
      lowerWeight q x H = 0 ∨ lowerWeight q x H = 1 := by
  intro H hH hc
  have hh := weighted_determination q hq U hU x q hrow H hH hc
  have hn : (↑q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [div_self hn] at hh
  rcases hbin H hH hc with h|h
  · right
    linarith
  · left
    linarith

end Chouinard.Sharp
