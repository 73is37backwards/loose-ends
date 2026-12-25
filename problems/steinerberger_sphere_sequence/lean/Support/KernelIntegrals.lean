module

public import problems.steinerberger_sphere_sequence.lean.Support.ProjectedKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open MeasureTheory Set
namespace DistanceVariance.ProjectedKernel

/-- Exact remainder integral for the quartic lower bound in dimension four. -/
theorem cubic_remainder_integral (a : ℝ) :
    ∫ s in (0:ℝ)..a, (a-s)^3*s = a^5/20 := by
  let F : ℝ → ℝ := fun s => a^3*s^2/2-a^2*s^3+3*a*s^4/4-s^5/5
  have H (s : ℝ) : HasDerivAt F ((a-s)^3*s) s := by
    dsimp [F]
    convert (((((hasDerivAt_pow 2 s).const_mul (a^3)).div_const 2).sub
      ((hasDerivAt_pow 3 s).const_mul (a^2))).add
      (((hasDerivAt_pow 4 s).const_mul (3*a)).div_const 4)).sub
      ((hasDerivAt_pow 5 s).div_const 5) using 1; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => H s)
    (Continuous.intervalIntegrable (by fun_prop) ..)]; dsimp [F]; ring

/-- Actual cosine integral for the 3D angular distance. No antiderivative or moments
are left as hypotheses; the identification of uniform sphere height with uniform cosine
is the separate geometric bridge. Includes a zero radius and equal radii. -/
theorem cosine_integral (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    (1/2:ℝ) * (∫ z in (-1:ℝ)..1, Real.sqrt (a^2+s^2-2*a*s*z)) = mean3 s a := by
  obtain rfl|ha := eq_or_lt_of_le ha
  · simp [mean3,hs,Real.sqrt_sq hs]; ring
  obtain rfl|hs := eq_or_lt_of_le hs
  · simp [mean3,ha.not_ge,Real.sqrt_sq ha.le]; ring
  let L : ℝ → ℝ := fun z => a^2+s^2-2*a*s*z
  let F : ℝ → ℝ := fun z => -((L z)^((3:ℝ)/2))/(3*a*s)
  have deriv (z : ℝ) : HasDerivAt F (Real.sqrt (L z)) z := by
    have H : HasDerivAt L (-(2*a*s)) z := by
      convert (hasDerivAt_const z (a^2+s^2)).sub ((hasDerivAt_id z).const_mul (2*a*s)) using 1 <;> simp [L]; rfl
    have W := (Real.hasDerivAt_rpow_const (x:=L z) (p:=(3:ℝ)/2) (Or.inr (by norm_num))).comp z H
    have G := W.neg.div_const (3*a*s)
    change HasDerivAt F _ z at G
    convert G using 1
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2-1=1/2 by norm_num]
    field_simp
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (fun z _ => deriv z) (Continuous.intervalIntegrable (by dsimp [L]; fun_prop) ..)
  change 1/2*(∫ z in (-1:ℝ)..1, Real.sqrt (L z)) = mean3 s a
  rw [I]; dsimp [F,L]
  have pow32 (x : ℝ) : (x^2)^((3:ℝ)/2)=|x|^3 := by
    rw [show (3:ℝ)/2 =(1/2:ℝ)*↑(3:ℕ) by norm_num,Real.rpow_mul_natCast (sq_nonneg _), ← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs]
  rw [show a^2+s^2-2*a*s*1=(a-s)^2 by ring, show a^2+s^2-2*a*s*(-1)=(a+s)^2 by ring,
    pow32,pow32,abs_of_pos (add_pos ha hs)]
  by_cases h : a ≤ s
  · rw [mean3,ite_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; field_simp; ring
  · rw [mean3,ite_eq_right h,abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]; field_simp; ring

/-- The averaged cubic correction for the projected four-ball. This is a true integral
against its radial density, including the integrable singularity at s=0. -/
theorem projected_ball_remainder {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ s in Ioc (0:ℝ) 1, (max (a-s) 0)^3/(3*s*a) * ((16/Real.pi)*s^2*Real.sqrt (1-s^2))
      ≤ (16/Real.pi)*a^4/60 := by
  let C := (16/Real.pi)/(3*a)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let F : ℝ → ℝ := fun s => C * ((a-s)^3*s) * Real.sqrt (1-s^2)
  let P : ℝ → ℝ := fun s => C * ((a-s)^3*s)
  have Eq : Set.EqOn
      (fun s : ℝ => (max (a-s) 0)^3/(3*s*a) * ((16/Real.pi)*s^2*Real.sqrt (1-s^2)))
      ((Ioc 0 a).indicator F) (Ioc 0 1) := by
    intro s hs
    by_cases h : s ≤ a
    · rw [indicator_of_mem (show s ∈ Ioc 0 a from ⟨hs.1,h⟩)]
      dsimp [F,C]
      rw [max_eq_left (sub_nonneg.mpr h)]; field_simp [ne_of_gt hs.1]
    · rw [indicator_of_notMem (show s ∉ Ioc 0 a from fun H => h H.2)]
      dsimp; rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]; simp
  rw [setIntegral_congr_fun measurableSet_Ioc Eq,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc le_rfl ha1)]
  have iF : IntegrableOn F (Ioc 0 a) := ((show Continuous F by dsimp [F]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have iP : IntegrableOn P (Ioc 0 a) := ((show Continuous P by dsimp [P]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have H := integral_mono_ae iF iP (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    dsimp [F,P]; apply mul_le_of_le_one_right (mul_nonneg hC (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) hs.1.le))
    exact (Real.sqrt_le_one).2 (by nlinarith [sq_nonneg s]))
  apply H.trans_eq
  change (∫ s in Ioc 0 a, C*((a-s)^3*s)) = _
  rw [integral_const_mul,←intervalIntegral.integral_of_le ha.le,cubic_remainder_integral]
  dsimp [C]; field_simp; ring

#print axioms cubic_remainder_integral
#print axioms cosine_integral
#print axioms projected_ball_remainder
end DistanceVariance.ProjectedKernel
