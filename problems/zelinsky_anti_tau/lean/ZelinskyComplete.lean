module

public import problems.zelinsky_anti_tau.lean.ZelinskyRef
public import problems.zelinsky_anti_tau.lean.ZelinskyLower
public import problems.zelinsky_anti_tau.lean.ZelinskyFinite

@[expose] public section

namespace Zelinsky

/-- Zelinsky (2002), Conjecture 56, for every integer n>3. -/
theorem conjecture56 (n : ℕ) (hn : 3<n) : refCount n < antiCount n := by
  by_cases hN : n≤441
  · exact finite_comparison n hn hN
  · have hs : 21≤n.sqrt := Nat.le_sqrt.mpr (by omega)
    have hsq := Nat.sqrt_le' n
    have hr : refCount n ≤ n/4+2*n.sqrt := ZelinskyRef.ref_upper n
    have hr' : (refCount n:ℚ) ≤ (n:ℚ)/4+2*(n.sqrt:ℚ) := by
      have hh : (refCount n:ℚ) ≤ ((n/4:ℕ):ℚ)+2*(n.sqrt:ℚ) := by exact_mod_cast hr
      have hdiv : ((n/4:ℕ):ℚ) ≤ (n:ℚ)/4 := by exact Nat.cast_div_le
      linarith
    have hsq' : (n.sqrt:ℚ)^2 ≤ (n:ℚ) := by exact_mod_cast hsq
    have hs' : (21:ℚ)≤n.sqrt := by exact_mod_cast hs
    have he : (n:ℚ)/4+2*(n.sqrt:ℚ) < (3:ℚ)*n/8-(n.sqrt:ℚ)/2-1/2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0≤(n.sqrt:ℚ) by positivity)]
    exact_mod_cast (lt_of_le_of_lt hr' (lt_of_lt_of_le he (anti_lower n)))

end Zelinsky
