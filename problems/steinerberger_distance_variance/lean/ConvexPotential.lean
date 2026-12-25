module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open MeasureTheory Set Metric
namespace DistanceVariance.ConvexPotential

/-- A convex radial potential can have positive excess inside a unit ball
only inside the indicated small core, where it is bounded by an affine cap. -/
theorem capped_unit_sign {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {A : ℝ} (hA : 0 ≤ A) (h0 : f 0 - f 1 ≤ A) (hc : f (1/3) ≤ f 1) :
    (∀ t, 0 ≤ t → t ≤ 1 → f t - f 1 ≤ A * max (1-3*t) 0) ∧
    ∀ t, 1 ≤ t → f 1 ≤ f t := by
  have Hc : (1 / 3 : ℝ) ∈ Ici 0 := by norm_num
  have H1 : (1:ℝ) ∈ Ici 0 := by norm_num
  constructor
  · intro t ht ht1
    by_cases h : t ≤ 1/3
    · have hleft : 0 ≤ 1-3*t := by linarith
      have hw : (1-3*t)+(3*t) = 1 := by ring
      have H := hf.2 (show (0:ℝ) ∈ Ici 0 by simp) Hc hleft (by positivity : 0 ≤ 3*t) hw
      simp only [smul_eq_mul] at H
      rw [show (1-3*t)*0 + (3*t)*(1/3)=t by ring] at H
      rw [max_eq_left hleft]
      nlinarith only [H, mul_le_mul_of_nonneg_left h0 hleft,
        mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3*t)]
    · have H := hf.le_max_of_mem_Icc Hc H1 ⟨le_of_not_ge h,ht1⟩
      rw [max_eq_right hc] at H
      exact (sub_nonpos.mpr H).trans (mul_nonneg hA (le_max_right _ _))
  · intro t ht
    obtain h|h := eq_or_lt_of_le ht
    · simp [← h]
    · have H := hf.slope_mono_adjacent Hc (show t ∈ Ici 0 by exact zero_le_one.trans ht)
          (by norm_num : (1/3:ℝ) < 1) h
      have hnn : 0 ≤ (f 1 - f (1/3)) / (1 - 1/3) := by positivity
      exact sub_nonneg.mp (by simpa using (le_div_iff₀ (sub_pos.mpr h)).mp (hnn.trans H))

/-- A four-dimensional radial integral, not a discretized certificate. -/
theorem cap_integral_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 4) :
    (∫ x, max (1-3*‖x‖^2) 0 ∂μ) = μ.real (ball 0 1)/27 := by
  let r := Real.sqrt (1/3)
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r^2 = (1:ℝ)/3 := Real.sq_sqrt (by norm_num)
  have Hp : (∫ t in Ioi (0 : ℝ), t^3 * max (1-3*t^2) 0) =
      ∫ t in Ioc (0 : ℝ) r, (t^3-3*t^5) := by
    have Eq : Set.EqOn (fun t : ℝ => t^3 * max (1-3*t^2) 0)
        ((Ioc 0 r).indicator (fun t : ℝ => t^3-3*t^5)) (Ioi 0) := by
      intro t ht
      change t^3 * max (1-3*t^2) 0 = _
      by_cases h : t ≤ r
      · rw [indicator_of_mem (show t ∈ Ioc 0 r from ⟨ht,h⟩)]
        rw [max_eq_left (show 0 ≤ 1-3*t^2 by nlinarith [sq_le_sq' (by linarith [ht.out] : -r ≤ t) h])]; ring
      · rw [indicator_of_notMem (show t ∉ Ioc 0 r from fun H => h H.2)]
        rw [max_eq_right (show 1-3*t^2 ≤ 0 by nlinarith [sq_le_sq' (by linarith [ht.out] : -t ≤ r) (le_of_not_ge h)])]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi Eq, setIntegral_indicator measurableSet_Ioc]
    rw [inter_eq_right.mpr (show Ioc (0 : ℝ) r ⊆ Ioi 0 from fun _ ht => ht.1)]
  have Hpoly : (∫ t in Ioc (0:ℝ) r, t^3-3*t^5) = 1/108 := by
    rw [← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..), intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    have h4 : r^4=(1:ℝ)/9 := by nlinarith only [congrArg (fun z : ℝ => z^2) hr2]
    have h6 : r^6=(1:ℝ)/27 := by nlinarith only [congrArg (fun z : ℝ => z^3) hr2]
    norm_num
    rw [h4,h6]; norm_num
  have H := integral_fun_norm_addHaar μ (fun t : ℝ => max (1-3*t^2) 0)
  simp only [hd, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul, smul_eq_mul] at H
  rw [Hp,Hpoly] at H; simpa using (by linarith only [H] : (∫ x, max (1-3*‖x‖^2) 0 ∂μ) = μ.real (ball 0 1)/27)

/-- The actual integral cap comparison for a measurable competing set versus the unit ball,
valid for Haar volume in every four-dimensional real normed space. The squared-norm radial
profile is arbitrary convex subject to the stated two endpoint inequalities. -/
theorem four_bathtub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 4)
    (S : Set E) (hS : MeasurableSet S) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {A : ℝ} (hA : 0 ≤ A) (h0 : f 0 - f 1 ≤ A) (hc : f (1/3) ≤ f 1)
    (iS : IntegrableOn (fun x : E => f (‖x‖^2) - f 1) S μ)
    (iB : IntegrableOn (fun x : E => f (‖x‖^2) - f 1) (ball 0 1) μ) :
    (∫ x in ball 0 1, (f (‖x‖^2) - f 1) ∂μ) - (∫ x in S, (f (‖x‖^2) - f 1) ∂μ)
      ≤ A * (μ.real (ball 0 1)/27) := by
  classical
  let B : Set E := ball 0 1
  let g := fun x : E => f (‖x‖^2)-f 1
  let K := fun x : E => max (1-3*‖x‖^2) 0
  have Kval : ∫ x, K x ∂μ = μ.real (ball 0 1)/27 := cap_integral_four μ hd
  have hp : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have Ki : Integrable K μ := Integrable.of_integral_ne_zero (by rw [Kval]; positivity)
  have i1 : Integrable (B.indicator g) μ := iB.integrable_indicator measurableSet_ball
  have i2 : Integrable (S.indicator g) μ := iS.integrable_indicator hS
  obtain ⟨hin,hout⟩ := capped_unit_sign hf hA h0 hc
  have pp : ∀ x, B.indicator g x - S.indicator g x ≤ A*K x := by
    intro x
    have Hpos : 0 ≤ A*K x := mul_nonneg hA (le_max_right _ _)
    by_cases hB : x ∈ B <;> by_cases hs : x ∈ S
    · simp [hB,hs,Hpos]
    · simp only [indicator_of_mem hB,indicator_of_notMem hs,sub_zero]
      have hn : ‖x‖ < 1 := by simpa [B, mem_ball, dist_zero_right] using hB
      exact hin (‖x‖^2) (sq_nonneg _) (by nlinarith [sq_le_sq' (by linarith [norm_nonneg x] : -1 ≤ ‖x‖) hn.le])
    · simp only [indicator_of_notMem hB,indicator_of_mem hs,zero_sub]
      have hn : 1 ≤ ‖x‖ := by simpa [B, mem_ball, dist_zero_right] using hB
      have H := hout (‖x‖^2) (by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hn])
      dsimp [g]; linarith
    · simp [hB,hs,Hpos]
  have H := integral_mono (i1.sub i2) (Ki.const_mul A) pp
  change (∫ x, B.indicator g x - S.indicator g x ∂μ) ≤ ∫ x, A*K x ∂μ at H
  rw [integral_sub i1 i2, integral_indicator measurableSet_ball, integral_indicator hS,
      integral_const_mul, Kval] at H
  exact H

#print axioms capped_unit_sign
#print axioms cap_integral_four
#print axioms four_bathtub
end DistanceVariance.ConvexPotential
