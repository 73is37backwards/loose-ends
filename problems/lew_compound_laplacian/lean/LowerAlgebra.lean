module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace LewLower

/-- After h=q−1 holes, the largest possible inside-edge penalty is h(h−1)/2. -/
theorem gain_estimate (q g : ℝ) (hq : 2 ≤ q)
    (hg : q*(q-1) - (q-1)*(q-2)/2 ≤ g) : q^2/2 ≤ g := by nlinarith

/-- Explicit cubic form of the all-k lower estimate, avoiding any implicit
    convention about real fractional powers. -/
theorem lower_scale_cube (k s g : ℝ) (hk : 0 ≤ k)
    (hks : k ≤ 32*s^3) (hg : s^4 / 2 ≤ g) : k^4 ≤ 8388608 * g^3 := by
  have h₁ := pow_le_pow_left₀ hk hks 4
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ s^4/2) hg 3
  calc k^4 ≤ (32*s^3)^4 := h₁
       _ = 8388608 * (s^4/2)^3 := by ring
       _ ≤ 8388608 * g^3 := by linarith

end LewLower
#print axioms LewLower.gain_estimate
#print axioms LewLower.lower_scale_cube
