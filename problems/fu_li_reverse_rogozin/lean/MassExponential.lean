module

public import problems.fu_li_reverse_rogozin.lean.Hazard
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace ReverseRogozin

def densityMeasure (f : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem density_probability {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (h1 : ∫ x, f x = 1) : IsProbabilityMeasure (densityMeasure f) := by
  constructor
  have H := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable
  have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).1 hf.hasFiniteIntegral
  rw [h1] at H
  unfold densityMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ENNReal.ofReal_toReal hfin.ne, ← H]
  norm_num

theorem cdf_density {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (h1 : ∫ x, f x = 1) (x : ℝ) : cdf (densityMeasure f) x = leftMass f x := by
  have := density_probability hf hn h1
  rw [cdf_eq_real, densityMeasure, withDensity_real_apply _ measurableSet_Iic, leftMass,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.integrableOn.aestronglyMeasurable]

theorem leftMass_nonneg {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ leftMass f x :=
  integral_nonneg hn

theorem leftMass_mono {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) : Monotone (leftMass f) := by
  intro x y hxy
  have H := intervalIntegral.integral_Iic_sub_Iic (a:=x) (b:=y) hf.integrableOn hf.integrableOn
  have h := intervalIntegral.integral_nonneg (μ:=volume) hxy (fun u _ => hn u)
  unfold leftMass
  linarith

theorem rightMass_antitone {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) : Antitone (rightMass f) := by
  intro x y hxy
  linarith [left_add_right_mass hf x, left_add_right_mass hf y, leftMass_mono hf hn hxy]

theorem leftMass_diff_le {f : ℝ → ℝ} (hf : Integrable f) {M : ℝ} (hM : ∀ x, f x ≤ M)
    {x y : ℝ} (hxy : x ≤ y) : leftMass f y - leftMass f x ≤ M * (y-x) := by
  unfold leftMass
  rw [intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  have H := intervalIntegral.integral_mono_on (μ:=volume) hxy hf.intervalIntegrable (intervalIntegrable_const (c:=M)) (fun z _ => hM z)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using H

theorem leftMass_continuous {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    {M : ℝ} (hm : 0 ≤ M) (hM : ∀x, f x ≤ M) : Continuous (leftMass f) := by
  have H : LipschitzWith M.toNNReal (leftMass f) := by
    rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hm]
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy|hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (leftMass_mono hf hn hxy)), abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [leftMass_diff_le hf hM hxy]
    · rw [abs_of_nonneg (sub_nonneg.mpr (leftMass_mono hf hn hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact leftMass_diff_le hf hM hyx
  exact H.continuous

/-- The exponential differential comparison, proved by equal subdivisions, so no
    differentiability of a density (including at support endpoints) is required. -/
theorem expo_growth {F : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (_hFa : 0 ≤ F a)
    (hstep : ∀ x y, a ≤ x → x ≤ y → y ≤ b → F x * (1+c*(y-x)) ≤ F y) :
    F a * Real.exp (c*(b-a)) ≤ F b := by
  have hall (n : ℕ) (hn : 0 < n) : F a * (1+c*(b-a)/(n:ℝ))^n ≤ F b := by
    let d := (b-a)/(n:ℝ)
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hnr.le
    have hdn : (n:ℝ)*d = b-a := by dsimp [d]; field_simp [hnr.ne']
    have hdK : ∀ k : ℕ, k ≤ n → F a * (1+c*d)^k ≤ F (a+(k:ℝ)*d) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hsk : ((k+1:ℕ):ℝ) ≤ n := by exact_mod_cast hk
        have hlo : a ≤ a+(k:ℝ)*d := by linarith [mul_nonneg (Nat.cast_nonneg k) hd]
        have hhi : a+((k+1:ℕ):ℝ)*d ≤ b := by nlinarith [mul_le_mul_of_nonneg_right hsk hd]
        have hxy : a+(k:ℝ)*d ≤ a+((k+1:ℕ):ℝ)*d := by simp [Nat.cast_add]; linarith
        have hstep' := hstep _ _ hlo hxy hhi
        have he : a+((k+1:ℕ):ℝ)*d-(a+(k:ℝ)*d)=d := by push_cast; ring
        rw [he] at hstep'
        rw [pow_succ, ← mul_assoc]
        apply (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (by positivity)).trans
        simpa [Nat.succ_eq_add_one] using hstep'
    have H := hdK n le_rfl
    have he : a+(n:ℝ)*d=b := by linarith
    rw [he, show c*d = c*(b-a)/(n:ℝ) by dsimp [d]; ring] at H
    exact H
  apply le_of_tendsto ((Real.tendsto_one_add_div_pow_exp (c*(b-a))).const_mul (F a))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using hall n hn

theorem leftMass_step {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hLC : LogConcave f) {x y m : ℝ} (hxy : x ≤ y) (hym : y ≤ m)
    (hp : 0 < leftMass f m) :
    leftMass f x * (1+(f m / leftMass f m)*(y-x)) ≤ leftMass f y := by
  have hc : 0 ≤ f m / leftMass f m := div_nonneg (hn _) hp.le
  have hpoint : ∀ t ∈ Icc x y, (f m / leftMass f m)*leftMass f x ≤ f t := by
    intro t ht
    have H := left_hazard hf hn hLC (ht.2.trans hym)
    have K := mul_le_mul_of_nonneg_left (leftMass_mono hf hn ht.1) hc
    have H' : (f m / leftMass f m)*leftMass f t ≤ f t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      exact H
    exact K.trans H'
  have H := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c:=(f m / leftMass f m)*leftMass f x)) hf.intervalIntegrable hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn] at H
  change (y-x)*(f m / leftMass f m*leftMass f x) ≤ leftMass f y-leftMass f x at H
  nlinarith

theorem leftMass_growth {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hLC : LogConcave f) {x y m : ℝ} (hxy : x ≤ y) (hym : y ≤ m)
    (hp : 0 < leftMass f m) :
    leftMass f x * Real.exp (f m / leftMass f m * (y-x)) ≤ leftMass f y := by
  apply expo_growth hxy (div_nonneg (hn _) hp.le) (leftMass_nonneg hn x)
  intro u v _ huv hv
  exact leftMass_step hf hn hLC huv (hv.trans hym) hp

theorem rightMass_step {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hLC : LogConcave f) {x y m : ℝ} (hxy : x ≤ y) (hmx : m ≤ x)
    (hq : 0 < rightMass f m) :
    rightMass f y * (1+(f m / rightMass f m)*(y-x)) ≤ rightMass f x := by
  have hc : 0 ≤ f m / rightMass f m := div_nonneg (hn _) hq.le
  have hpoint : ∀ t ∈ Icc x y, (f m / rightMass f m)*rightMass f y ≤ f t := by
    intro t ht
    have H := right_hazard hf hn hLC (hmx.trans ht.1)
    have K := mul_le_mul_of_nonneg_left (rightMass_antitone hf hn ht.2) hc
    have H' : (f m / rightMass f m)*rightMass f t ≤ f t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq]
      exact H
    exact K.trans H'
  have H := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c:=(f m / rightMass f m)*rightMass f y)) hf.intervalIntegrable hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn] at H
  change (y-x)*(f m / rightMass f m*rightMass f y) ≤ leftMass f y-leftMass f x at H
  have L := left_add_right_mass hf x
  have R := left_add_right_mass hf y
  nlinarith

theorem rightMass_growth {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hLC : LogConcave f) {x y m : ℝ} (hxy : x ≤ y) (hmx : m ≤ x)
    (hq : 0 < rightMass f m) :
    rightMass f y * Real.exp (f m / rightMass f m * (y-x)) ≤ rightMass f x := by
  have H := expo_growth (F:=fun u => rightMass f (-u)) (a:= -y) (b:= -x)
    (neg_le_neg hxy) (div_nonneg (hn _) hq.le) (integral_nonneg hn : 0 ≤ rightMass f (-(-y)))
    (fun u v _ huv hv => by
      have H' := rightMass_step hf hn hLC (neg_le_neg huv) (hmx.trans (by linarith : x ≤ -v)) hq
      convert H' using 1; ring)
  simpa [show -x - -y=y-x by ring] using H

end ReverseRogozin
#print axioms ReverseRogozin.leftMass_growth
#print axioms ReverseRogozin.rightMass_growth
