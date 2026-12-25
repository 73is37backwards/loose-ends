module

public import problems.steinerberger_distance_variance.lean.HighDimRadial
public import problems.steinerberger_distance_variance.lean.HighDimBeta
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimLaw
open MeasureTheory Set intervalIntegral
open scoped ENNReal
open HighDimRadial
def radLaw (L : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 L)).withDensity (fun t => ENNReal.ofReal (Real.exp (-t)/Z L))

theorem rad_integral {L : ℝ} (hl : 0<L) (f : ℝ→ℝ) :
    (∫ t, f t ∂radLaw L) = (∫ t in (0:ℝ)..L, f t*Real.exp (-t))/Z L := by
  rw [radLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  rw [intervalIntegral.integral_of_le hl.le]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (Z_pos hl).le),smul_eq_mul]
  rw [←MeasureTheory.integral_div]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem rad_prob {L : ℝ} (hl : 0<L) : IsProbabilityMeasure (radLaw L) := by
  have h := rad_integral hl (fun _ => (1:ℝ))
  have hs : (∫ _ : ℝ, (1:ℝ) ∂radLaw L)=1 := by rw [h]; simp only [one_mul]; rw [exp_neg_int,div_self (Z_pos hl).ne']
  simp only [MeasureTheory.integral_const,smul_eq_mul,mul_one] at hs
  exact isProbabilityMeasure_iff_real.mpr hs

theorem rad_support (L : ℝ) : ∀ᵐ t ∂radLaw L, 0≤t ∧ t≤L := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b:=L))] with z hz
  exact ⟨hz.1.le,hz.2⟩

theorem rad_power_integrable {L : ℝ} (hl : 0<L) (k : ℕ) :
    Integrable (fun t : ℝ => t^k) (radLaw L) := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hl
  apply Integrable.of_bound (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t^k) (radLaw L)) (L^k)
  filter_upwards [rad_support L] with t ht
  rw [Real.norm_eq_abs,abs_pow,abs_of_nonneg ht.1]
  exact pow_le_pow_left₀ ht.1 ht.2 _

theorem rad_moments (L : ℝ) (hl : 0<L) (k : ℕ) :
    (∫ t, t^k ∂radLaw L)=moment L k := rad_integral hl _

theorem rad_moment_uniform {δ L : ℝ} (hδ : 0<δ) (hL : δ≤L) (k : ℕ) :
    (∫ t,t^k ∂radLaw L) ≤ (4:ℝ)^(k+1)*(k.factorial:ℝ)/Z δ := by
  rw [rad_integral (hδ.trans_le hL)]
  simpa using weighted_moment_bound hδ hL (show (0:ℝ)≤1/2 by norm_num) k

theorem rad_pair_support (L : ℝ) (hL : 0<L) : ∀ᵐ p ∂(radLaw L).prod (radLaw L), 0≤p.1 ∧ p.1≤L ∧ 0≤p.2 ∧ p.2≤L := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hL
  have hmeas : MeasurableSet {p : ℝ × ℝ | 0≤p.1 ∧ p.1≤L ∧ 0≤p.2 ∧ p.2≤L} := by measurability
  have h1 := (Measure.ae_prod_iff_ae_ae hmeas).mpr (show ∀ᵐ x ∂radLaw L, ∀ᵐ y ∂radLaw L,
    0≤x ∧ x≤L ∧ 0≤y ∧ y≤L by
      filter_upwards [rad_support L] with x hx
      filter_upwards [rad_support L] with y hy
      exact ⟨hx.1,hx.2,hy.1,hy.2⟩)
  exact h1

end DistanceVariance.HighDimLaw
