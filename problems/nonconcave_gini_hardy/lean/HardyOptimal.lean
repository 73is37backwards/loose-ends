module

public import problems.nonconcave_gini_hardy.lean.GiniPower
public import problems.nonconcave_gini_hardy.lean.HarmonicLower

set_option warningAsError true
@[expose] public section

open Set
open scoped BigOperators

namespace GiniHardy

/-- On the harmonic test sequence the negative power sum becomes the positive
power sum of consecutive integers. -/
theorem S_harmonic (u : ℝ) (n : ℕ) :
    S u GiniHardyLower.harmonic n = GiniHardyLower.powerSum u n := by
  unfold S GiniHardyLower.harmonic GiniHardyLower.powerSum
  apply Finset.sum_congr rfl
  intro i hi
  have hp : 0 ≤ (i:ℝ)+1 := by positivity
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) hp, Real.one_rpow, Real.rpow_neg hp]
  simp

theorem G_harmonic (u v : ℝ) (n : ℕ) :
    G u v GiniHardyLower.harmonic (n+1) = GiniHardyLower.trialMean u v n := by
  unfold G ratio GiniHardyLower.trialMean
  rw [S_harmonic, S_harmonic]

/-- No finite Hardy bound can use a smaller constant, even restricted to the
harmonic test sequence. -/
theorem finite_constant_lower {u v L : ℝ} (hu : 0 < u) (huv : u < v)
    (bound : ∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → ∀ N : ℕ,
      ∑ i ∈ Finset.range N, G u v x (i+1) ≤ L * ∑ i ∈ Finset.range N, x i) :
    C u v ≤ L := by
  change GiniHardyLower.constant u v ≤ L
  apply GiniHardyLower.sharp_lower hu huv
  intro N
  have hp (i : ℕ) : 0 < GiniHardyLower.harmonic i := by
    unfold GiniHardyLower.harmonic
    positivity
  simpa only [G_harmonic] using bound GiniHardyLower.harmonic hp N

/-- Exact optimal (least) finite Hardy constant for distinct negative Gini
parameters p=-u and q=-v, 0<u<v. -/
theorem optimal_finite_hardy_constant {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    IsLeast {L : ℝ | ∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → ∀ N : ℕ,
      ∑ i ∈ Finset.range N, G u v x (i+1) ≤ L * ∑ i ∈ Finset.range N, x i} (C u v) := by
  constructor
  · intro x hx N
    exact finite_power_bound hu huv x hx N
  · intro L hL
    exact finite_constant_lower hu huv hL

end GiniHardy

