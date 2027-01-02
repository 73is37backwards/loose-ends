module

public import problems.tenenbaum_occupancy_linear_upper.lean.Main
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.UyarDischarge

@[expose] public section

open Occupancy MeasureTheory ProbabilityTheory Filter Set Finset ErdosHall
open scoped ENNReal Topology
namespace Occupancy
noncomputable section

/-- The already verified model upper estimate, together with the verified
bounded Lipschitz limit, gives the old small-ratio counting premise. The
ramp only needs convergence against a bounded Lipschitz function, so this
argument does not presuppose continuity of the CDF being proved. -/
theorem smallRatioBound_proved (hQ : MertensRecipQuant) :
    SmallRatioBound upperDyadicRatio := by
  let e := primeEnumeration
  obtain ⟨C,hC,hu⟩ := occupancyLaw_linear_upper e hQ
  let K := (2*C)/(Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro ε hε hε1 δ hδ
  let R := ramp (ε+ε) ε
  have hμ : (∫ x,R x ∂occupancyLaw e) ≤ 2*C*ε := by
    have h := (ramp_integral_upper (occupancyLaw e) (ε+ε) hε).trans
      (hu (ε+ε) (by linarith))
    dsimp [R]
    nlinarith
  have hconv := upper_bounded_lip_law e Uyar.splitAverage
    uyarCollision_proved uyarMixing_proved R ε⁻¹ 1
    (inv_nonneg.mpr hε.le) (by norm_num)
    (ramp_Lip hε (ε+ε)) (ramp_abs_bound (ε+ε) ε)
  have hK : 2*C*ε ≤ K*ε*Real.log (2/ε) := by
    have hmono : Real.log 2 ≤ Real.log (2/ε) :=
      Real.log_le_log (by norm_num) (by
        apply (le_div_iff₀ hε).mpr
        linarith)
    have hnon : 0 ≤ K*ε := by dsimp [K];positivity
    have heq : K*ε*Real.log 2 = 2*C*ε := by
      dsimp [K]
      field_simp [hlog.ne']
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hmono hnon
  filter_upwards [hconv.eventually_lt_const
      (show (∫ x,R x ∂occupancyLaw e) < 2*C*ε+δ by linarith)] with N hN
  have havg : distributionCount upperDyadicRatio ε N ≤
      naturalAverage (R ∘ upperDyadicRatio) N := by
    rw [←naturalAverage_indicator]
    apply naturalAverage_mono
    intro n
    dsimp [R]
    simpa only [Function.comp_apply,add_sub_cancel_right] using
      ramp_indicator_lower hε (ε+ε) (upperDyadicRatio n)
  exact havg.trans (hN.le.trans (add_le_add_left hK δ))

-- Old conditional theorems are preserved for interface compatibility.

theorem tenenbaum_occupancy_continuity_real_proved
    (hQ:MertensRecipQuant)
 :
    ∃ ν : ℝ→ℝ, Continuous ν ∧ Monotone ν ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      ∀ z, Tendsto (realDistributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount openDyadicRatio z) atTop (𝓝 (ν z)) :=
  tenenbaum_occupancy_continuity_real hQ Uyar.splitAverage uyarCollision_proved uyarMixing_proved (smallRatioBound_proved hQ)

theorem occupancyLaw_full_support_proved (e:ℕ≃Nat.Primes) (hQ:MertensRecipQuant)
 :
    ∀ a b:ℝ,0≤a → b≤1 → a<b → 0<occupancyLaw e (Ioo a b) :=
  OccupancySupport.occupancyLaw_full_support e hQ Uyar.splitAverage uyarCollision_proved uyarMixing_proved (smallRatioBound_proved hQ)

theorem tenenbaum_occupancy_strict_increasing_proved
    (hQ:MertensRecipQuant)
 :
    ∃ ν : ℝ→ℝ, Continuous ν ∧ Monotone ν ∧ StrictMonoOn ν (Icc 0 1) ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      ∀ z, Tendsto (realDistributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount openDyadicRatio z) atTop (𝓝 (ν z)) :=
  OccupancySupport.tenenbaum_occupancy_strict_increasing hQ Uyar.splitAverage uyarCollision_proved uyarMixing_proved (smallRatioBound_proved hQ)

theorem tenenbaum_occupancy_linear_lower_proved
    (hQ:MertensRecipQuant)
 :
    ∃ ν:ℝ→ℝ,Continuous ν ∧ Monotone ν ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      (∀ z,Tendsto (realDistributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount openDyadicRatio z) atTop (𝓝 (ν z))) ∧
      ∃ c:ℝ,0<c ∧ ∀z:ℝ,0<z→z<1→c*z≤ν z :=
  tenenbaum_occupancy_linear_lower hQ Uyar.splitAverage uyarCollision_proved uyarMixing_proved (smallRatioBound_proved hQ)

theorem tenenbaum_occupancy_linear_order_proved
    (hQ:MertensRecipQuant)
 :
    ∃ ν : ℝ→ℝ, Continuous ν ∧ Monotone ν ∧ StrictMonoOn ν (Icc 0 1) ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      (∀ z,Tendsto (realDistributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount openDyadicRatio z) atTop (𝓝 (ν z))) ∧
      ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ z:ℝ,0<z→z<1→c*z≤ν z ∧ ν z≤C*z :=
  tenenbaum_occupancy_linear_order hQ Uyar.splitAverage uyarCollision_proved uyarMixing_proved (smallRatioBound_proved hQ)

end
end Occupancy
