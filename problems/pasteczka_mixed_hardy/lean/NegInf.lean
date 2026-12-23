module

public import problems.pasteczka_mixed_hardy.lean.Sharp

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Finset

namespace PasteczkaHardy

/-- The extension P_{-∞} = minimum, with a totalization at the empty set. -/
noncomputable def minMean {α : Type*} (T : Finset α) (x : α → ℝ) : ℝ :=
  if h : T.Nonempty then T.inf' h x else 0

theorem minMean_pos {α : Type*} {T : Finset α} (hT : T.Nonempty) {x : α → ℝ}
    (hx : ∀ i∈T, 0<x i) : 0 < minMean T x := by
  rw [minMean,dite_eq_left hT]
  obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' hT x
  rw [he]
  exact hx i hi

theorem minMean_le_geometric {α : Type*} {T : Finset α} (hT : T.Nonempty) {x : α → ℝ}
    (hx : ∀ i∈T, 0<x i) : minMean T x ≤ powerMean T 0 x := by
  have hm := minMean_pos hT hx
  have he (i : α) (hi : i∈T) : minMean T x ≤ x i := by
    rw [minMean,dite_eq_left hT]
    exact inf'_le x hi
  have H := prod_le_prod₀ (s:=T) (f:=fun _ => minMean T x) (g:=x) (fun _ _ => hm.le) he
  rw [prod_const] at H
  have hc : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have H' := Real.rpow_le_rpow (pow_nonneg hm.le _) H (inv_nonneg.mpr hc.le)
  rw [← Real.rpow_natCast,← Real.rpow_mul hm.le,mul_inv_cancel₀ hc.ne',Real.rpow_one] at H'
  simpa [powerMean] using H'

/-- Mixed mean with inner parameter negative infinity. -/
noncomputable def mixedMinMean {α : Type*} [DecidableEq α] (T : Finset α) (k : ℕ) (s : ℝ)
    (x : α → ℝ) : ℝ :=
  if k ≤ T.card then powerMean (T.powersetCard k) s (fun U => minMean U x) else minMean T x

theorem mixedMinMean_pos {T : Finset ℕ} (hT : T.Nonempty) {k : ℕ} (hk : 0<k)
    (s : ℝ) {x : ℕ → ℝ} (hx : ∀ i∈T, 0<x i) : 0 < mixedMinMean T k s x := by
  unfold mixedMinMean
  split_ifs with hkn
  · apply powerMean_pos (powersetCard_nonempty.mpr hkn)
    intro U hU
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    exact minMean_pos (card_pos.mp (hcard ▸ hk)) (fun i hi => hx i (hsub hi))
  · exact minMean_pos hT hx

theorem mixedMinMean_le_mixedZero {T : Finset ℕ} (hT : T.Nonempty) {k : ℕ} (hk : 0<k)
    {s : ℝ} (hs : 0<s) {x : ℕ → ℝ} (hx : ∀ i∈T, 0<x i) :
    mixedMinMean T k s x ≤ mixedMean T k s 0 x := by
  unfold mixedMinMean mixedMean
  split_ifs with hkn
  · apply powerMean_mono_pos _ hs
    · intro U hU
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
      exact (minMean_pos (card_pos.mp (hcard ▸ hk)) (fun i hi => hx i (hsub hi))).le
    · intro U hU
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
      exact minMean_le_geometric (card_pos.mp (hcard ▸ hk)) (fun i hi => hx i (hsub hi))
  · exact minMean_le_geometric hT hx

noncomputable def prefixMixedMinMean (k : ℕ) (s : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  mixedMinMean (range (n+1)) k s x

/-- The Hardy region also contains the extended endpoint q=-∞. -/
theorem pasteczka_negative_infinity {k : ℕ} (hk : 2≤k) {s : ℝ} (hs : 1<s) (hsk : s<k)
    (x : ℕ → ℝ) (hx : ∀ i, 0<x i) (hS : Summable x) :
    Summable (prefixMixedMinMean k s x) ∧
    (∑' n, prefixMixedMinMean k s x n) ≤ (1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹)*(∑' n,x n) := by
  obtain ⟨hSum,hB⟩ := pasteczka_remaining_cases_unconditional hk hs hsk le_rfl x hx hS
  have hn (n : ℕ) : 0 ≤ prefixMixedMinMean k s x n := (mixedMinMean_pos
    (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) (by omega) s (fun i _ => hx i)).le
  have hle (n : ℕ) : prefixMixedMinMean k s x n ≤ prefixMixedMean k s 0 x n := mixedMinMean_le_mixedZero
    (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) (by omega) (by linarith) (fun i _ => hx i)
  have hMn := Summable.of_nonneg_of_le hn hle hSum
  exact ⟨hMn,(hMn.tsum_le_tsum hle hSum).trans hB⟩

end PasteczkaHardy
