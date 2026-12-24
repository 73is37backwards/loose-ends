module

public import problems.pasteczka_mixed_hardy.lean.Maclaurin

set_option warningAsError true
@[expose] public section

namespace PasteczkaHardy

/-- Sharp pointwise domination, with no external premises. -/
theorem mixed_mean_bound {T : Finset ℕ} (hT : T.Nonempty) {k : ℕ} (hk : 0 < k)
    {s q : ℝ} (hs : 0 < s) (hq : q ≤ 0) {x : ℕ → ℝ} (hx : ∀ i ∈ T, 0 < x i) :
    mixedMean T k s q x ≤ powerMean T (s/(k:ℝ)) x :=
  mixed_le_powerMean maclaurin_proved hT hk hs hq hx

/-- The full open Hardy region from Pasteczka (2015), with only the classical
Hardy–Landau theorem as an explicit external premise. -/
theorem pasteczka_2015_remaining_cases (hHardy : HardyLandau)
    {k : ℕ} (hk : 2 ≤ k) {s q : ℝ} (hs₁ : 1 < s) (hsk : s < k) (hq : q ≤ 0)
    (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (hSum : Summable x) :
    Summable (prefixMixedMean k s q x) ∧
    (∑' n, prefixMixedMean k s q x n) ≤ (1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹) * (∑' n, x n) :=
  remaining_cases_hardy maclaurin_proved hHardy hk hs₁ hsk hq x hx hSum

end PasteczkaHardy
