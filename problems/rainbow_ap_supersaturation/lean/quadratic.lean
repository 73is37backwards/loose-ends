module

public import problems.rainbow_ap_supersaturation.lean.QuadraticFarey
public import problems.rainbow_ap_supersaturation.lean.QuadraticSpecialize

@[expose] public section

namespace RainbowAmplification
theorem quadratic_bound_from_MV (AF : finiteRainbowTheorem) (MV : weightedFareySieve) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0≤n → ∀ c : ℕ → Fin 3, balanced n c →
      n^2 ≤ (24*10^6*1073741824^3)*(rainbows 0 (3*n) c).card :=
  quadratic_bound AF (weightedSieve_of_Farey MV)
theorem quadratic_bound_general_from_MV (AF : finiteRainbowTheorem) (MV : weightedFareySieve)
    (m J : ℕ) (hm : 2*m+2=1073741826) (hJval : J=1073741824) :
    ∀ n : ℕ, 2*J*roughPeriod m≤n → ∀ c : ℕ → Fin 3, balanced n c →
      n^2 ≤ (24*10^6*J^3)*(rainbows 0 (3*n) c).card :=
  quadratic_bound_general AF (weightedSieve_of_Farey MV) m J hm hJval
/-- The quadratic bound requires only the published weighted Farey sieve;
the finite rainbow theorem is discharged by the internal proof. -/
theorem quadratic_bound_from_MV_only (MV : weightedFareySieve) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0≤n → ∀ c : ℕ → Fin 3, balanced n c →
      n^2 ≤ (24*10^6*1073741824^3)*(rainbows 0 (3*n) c).card :=
  quadratic_bound_from_MV finiteRainbowTheorem_proved MV

theorem quadratic_bound_general_from_MV_only (MV : weightedFareySieve)
    (m J : ℕ) (hm : 2*m+2=1073741826) (hJval : J=1073741824) :
    ∀ n : ℕ, 2*J*roughPeriod m≤n → ∀ c : ℕ → Fin 3, balanced n c →
      n^2 ≤ (24*10^6*J^3)*(rainbows 0 (3*n) c).card :=
  quadratic_bound_general_from_MV finiteRainbowTheorem_proved MV m J hm hJval

theorem rainbow_count_upper (n : ℕ) (c : ℕ → Fin 3) :
    (rainbows 0 (3*n) c).card ≤ (3*n)^2 := by
  unfold rainbows
  calc
    _ ≤ ((Finset.Ico 0 (3*n)) ×ˢ (Finset.range (3*n-0))).card :=
      Finset.card_filter_le _ _
    _ = _ := by simp [Nat.Ico_zero_eq_range,pow_two]
#print axioms rainbow_count_upper
#print axioms quadratic_bound_from_MV
#print axioms quadratic_bound_general_from_MV
#print axioms quadratic_bound_from_MV_only
#print axioms quadratic_bound_general_from_MV_only
end RainbowAmplification
