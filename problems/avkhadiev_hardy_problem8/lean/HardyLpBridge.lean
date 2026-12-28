module
public import problems.avkhadiev_hardy_problem8.lean.HardyCutoff
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory
open scoped ENNReal
namespace HardyLpBridge
noncomputable section

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]

/-- The concrete finite-real-exponent version of the cutoff Minkowski estimate.
It yields integrability of the normalized gradient as well as an inequality of Bochner roots. -/
theorem root_minkowski_cutoff_ae
    (μ : Measure X) (p : ℝ) (hp : 1 ≤ p)
    (e : X → V) (g h : X → ℝ)
    (he : AEStronglyMeasurable e μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ)
    (hgi : Integrable (fun x => ‖g x‖ ^ p) μ)
    (hhi : Integrable (fun x => ‖h x‖ ^ p) μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hsplit : ∀ᵐ x ∂μ, ‖e x‖ ≤ g x+h x) :
    Integrable (fun x => ‖e x‖ ^ p) μ ∧
      (∫ x, ‖e x‖ ^ p ∂μ) ^ (1/p) ≤
        (∫ x, g x ^ p ∂μ) ^ (1/p) + (∫ x, h x ^ p ∂μ) ^ (1/p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let q := ENNReal.ofReal p
  have hq0 : q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp0)
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqr : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hq1 : 1 ≤ q := by
    change 1 ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hgLp : MemLp g q μ := (integrable_norm_rpow_iff hg hq0 hqt).mp (by simpa [hqr] using hgi)
  have hhLp : MemLp h q μ := (integrable_norm_rpow_iff hh hq0 hqt).mp (by simpa [hqr] using hhi)
  have hsplit' : ∀ᵐ x ∂μ, ‖e x‖ ≤ (g+h) x := hsplit
  have heLp : MemLp e q μ := (hgLp.add hhLp).mono' he hsplit'
  have hineq := HardyCutoff.weighted_minkowski_cutoff_ae μ q hq1 e g h he hgLp hhLp hsplit'
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hqt he,
    lpNorm_eq_integral_norm_rpow_toReal hq0 hqt hg,
    lpNorm_eq_integral_norm_rpow_toReal hq0 hqt hh, hqr] at hineq
  have hgint : (∫ x, ‖g x‖ ^ p ∂μ) = ∫ x, g x ^ p ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  have hhint : (∫ x, ‖h x‖ ^ p ∂μ) = ∫ x, h x ^ p ∂μ := by
    apply integral_congr_ae
    filter_upwards [hh0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  rw [hgint,hhint] at hineq
  constructor
  · simpa [hqr] using (integrable_norm_rpow_iff he hq0 hqt).mpr heLp
  · simpa [one_div] using hineq

/-- Constant factors pull outside integrated p-roots of nonnegative functions. -/
theorem integral_mul_root_ae (μ : Measure X) (p c : ℝ) (hp : 0 < p) (hc : 0 ≤ c)
    (f : X → ℝ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (∫ x, (c*f x)^p ∂μ)^(1/p) = c*(∫ x, (f x)^p ∂μ)^(1/p) := by
  have heq : (∫ x, (c*f x)^p ∂μ) = c^p * ∫ x, (f x)^p ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    exact Real.mul_rpow hc hx
  have hnon : 0 ≤ ∫ x, f x ^ p ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hf] with x hx
    exact Real.rpow_nonneg hx _
  rw [heq, Real.mul_rpow (Real.rpow_nonneg hc _) hnon, ← Real.rpow_mul hc]
  have he : p*(1/p) = 1 := by field_simp
  rw [he, Real.rpow_one]

variable [NormedSpace ℝ V]

/-- Positive distance normalization places the weighted energy into ordinary Lp. -/
theorem weighted_energy_identity (d p : ℝ) (hd : 0 < d) (hp : 0 < p) (G : V) :
    ‖d ^ (1-2/p) • G‖ ^ p = d ^ (p-2) * ‖G‖ ^ p := by
  have hd0 := Real.rpow_pos_of_pos hd (1-2/p)
  rw [norm_smul_of_nonneg hd0.le, Real.mul_rpow hd0.le (norm_nonneg G), ← Real.rpow_mul hd.le]
  congr 2
  field_simp

/-- Conversion holds in the Bochner integral for any measure with positive distance a.e. -/
theorem weighted_energy_integral (μ : Measure X) (p : ℝ) (hp : 0 < p)
    (d : X → ℝ) (G : X → V) (hd : ∀ᵐ x ∂μ, 0 < d x) :
    (∫ x, ‖d x^(1-2/p) • G x‖^p ∂μ) = ∫ x, d x^(p-2)*‖G x‖^p ∂μ := by
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  exact weighted_energy_identity (d x) p hx hp (G x)

/-- The same a.e. conversion preserves integrability in both directions. -/
theorem weighted_energy_integrable_iff (μ : Measure X) (p : ℝ) (hp : 0 < p)
    (d : X → ℝ) (G : X → V) (hd : ∀ᵐ x ∂μ, 0 < d x) :
    Integrable (fun x => ‖d x^(1-2/p) • G x‖^p) μ ↔
    Integrable (fun x => d x^(p-2)*‖G x‖^p) μ := by
  apply integrable_congr
  filter_upwards [hd] with x hx
  exact weighted_energy_identity (d x) p hx hp (G x)

end
end HardyLpBridge

#print axioms HardyLpBridge.root_minkowski_cutoff_ae
#print axioms HardyLpBridge.integral_mul_root_ae
#print axioms HardyLpBridge.weighted_energy_identity
#print axioms HardyLpBridge.weighted_energy_integral
#print axioms HardyLpBridge.weighted_energy_integrable_iff

end AvkhadievHardyProblem8
