module

public import problems.rainbow_ap_supersaturation.lean.QuadraticGeneral

@[expose] public section

namespace RainbowAmplification
theorem quadratic_bound (H : finiteRainbowTheorem) (HS : weightedSieve) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0≤n → ∀ c : ℕ → Fin 3, balanced n c →
      n^2 ≤ (24*10^6*1073741824^3)*(rainbows 0 (3*n) c).card := by
  refine ⟨_, quadratic_bound_general H HS 536870912 1073741824 (by decide) (by decide)⟩
#print axioms quadratic_bound
end RainbowAmplification
