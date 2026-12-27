module
public import Mathlib.Tactic
@[expose] public section
namespace BalancedBeta
theorem k_ge_16r {R k : ℕ} (hR : 4≤R) (hk : 2*R*(R+2)≤k) :
    16*(R-1)≤k := by
  have H : R-1+1=R := by omega
  zify at *
  nlinarith [sq_nonneg ((R:ℤ)-3)]
theorem width_localization {R k A : ℕ} (hR : 3≤R) (hk : 2*R*(R+2)≤k)
    (hA : A*(A+1)≤4*(R-1)*k)
    (h3 : R=3 → A*(A+1)≤7*k) : 2*A+1≤k := by
  by_contra! h
  have H : k≤2*A := by omega
  have hsq : k*k≤(2*A)*(2*A) := Nat.mul_le_mul H H
  have h2 : 2*k≤4*A := by omega
  have hkpos : 0<k := by nlinarith
  by_cases hR3 : R=3
  · have HA := h3 hR3
    subst R
    have Hk : 30≤k := by omega
    nlinarith
  · have HH := k_ge_16r (by omega : 4≤R) hk
    have Hmul := Nat.mul_le_mul_right k HH
    nlinarith
end BalancedBeta
