module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

set_option maxRecDepth 3000
namespace HardySphereCertificate
noncomputable section

open Real

/-- Uniform saving by cutting the corner of the vertical and radial routes. -/
theorem corner_saving :
    (2:ℝ)^(-10:ℤ) < Real.log ((1+1/64)/(1-1/64)) -
        (19/10)*(1/64)/(1-1/64) := by
  have h := Real.le_log_one_add_of_nonneg (x := (2:ℝ)/63) (by norm_num)
  rw [show (1+(2:ℝ)/63) = (1+1/64)/(1-1/64) by norm_num] at h
  norm_num at h ⊢
  linarith

/-- The area and travel-cost terms cancel at the spherical template;
the chord saving leaves a strict quantitative branching surplus. -/
theorem branching_arithmetic (P : ℝ) (hp : 3 ≤ P) (_hP : P ≤ 4) :
    1+(2:ℝ)^(-13:ℤ) <
      Real.exp (-(2:ℝ)^(-20:ℤ)) /
      (4*(1+(2:ℝ)^(-20:ℤ))^2) *
      (4-P*(4/5+3*(2:ℝ)^(-22:ℤ))^2
       + (4/5)*(4/5*P) + (4/5)*(3/10*P)*(2:ℝ)^(-10:ℤ)
       -(2:ℝ)^(-100:ℤ)) := by
  have he := Real.add_one_le_exp (-(2:ℝ)^(-20:ℤ))
  have hb : 0 ≤ (4-P*(4/5+3*(2:ℝ)^(-22:ℤ))^2
       + (4/5)*(4/5*P) + (4/5)*(3/10*P)*(2:ℝ)^(-10:ℤ)
       -(2:ℝ)^(-100:ℤ)) := by
    norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_right he hb
  norm_num at hmul ⊢
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by norm_num)).2
  linarith

theorem branching_pi :
    1+(2:ℝ)^(-13:ℤ) <
      Real.exp (-(2:ℝ)^(-20:ℤ)) /
      (4*(1+(2:ℝ)^(-20:ℤ))^2) *
      (4-Real.pi*(4/5+3*(2:ℝ)^(-22:ℤ))^2
       + (4/5)*(4/5*Real.pi) + (4/5)*(3/10*Real.pi)*(2:ℝ)^(-10:ℤ)
       -(2:ℝ)^(-100:ℤ)) :=
  by
    apply branching_arithmetic Real.pi _ Real.pi_le_four
    have h := Real.sin_lt (show 0 < Real.pi / 6 by positivity)
    rw [Real.sin_pi_div_six] at h
    linarith

/-- A positive explicit logarithmic branching premium. -/
theorem log_branching_premium {Z : ℝ} (hZ : 1+(2:ℝ)^(-13:ℤ) < Z) :
    (2:ℝ)^(-14:ℤ) < Real.log Z := by
  have h := Real.le_log_one_add_of_nonneg (x := (2:ℝ)^(-13:ℤ)) (by norm_num)
  have hmono := Real.log_lt_log (by positivity : 0 < 1+(2:ℝ)^(-13:ℤ)) hZ
  norm_num at h hmono ⊢
  linarith

/-- Exact rational bound for the final normalized transport estimate. -/
theorem effective_transport_bound (r A L δ : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ (2:ℝ)^(-60:ℤ))
    (hA : 0 ≤ A) (hA' : A ≤ 1+(2:ℝ)^(-30:ℤ))
    (hL : 0 ≤ L) (hL' : L ≤ 180)
    (hδ : (2:ℝ)^(-15:ℤ) ≤ δ) :
    Real.exp (80*r)*A*(L/(L+δ)) + 3*r*Real.exp (40*r) <
        1-(2:ℝ)^(-24:ℤ) := by
  have hdpos : 0 < L+δ := by linarith [show (0:ℝ) < (2:ℝ)^(-15:ℤ) by norm_num]
  have hratio : L/(L+δ) ≤ 1-(2:ℝ)^(-23:ℤ) := by
    apply (div_le_iff₀ hdpos).2
    have hh := mul_le_mul_of_nonneg_left hδ (show 0 ≤ (1-(2:ℝ)^(-23:ℤ)) by norm_num)
    norm_num at hh ⊢
    linarith
  have h80 : Real.exp (80*r) ≤ 1+(2:ℝ)^(-52:ℤ) := by
    have h := Real.abs_exp_sub_one_le (x:=80*r) (by rw [abs_of_nonneg (by positivity)]; norm_num at hr' ⊢; linarith)
    have h' := (le_abs_self (Real.exp (80*r)-1)).trans h
    rw [abs_of_nonneg (by positivity : 0 ≤ 80*r)] at h'
    norm_num at hr' ⊢
    linarith
  have h40 : Real.exp (40*r) ≤ 2 := by
    have h := Real.abs_exp_sub_one_le (x:=40*r) (by rw [abs_of_nonneg (by positivity)]; norm_num at hr' ⊢; linarith)
    have h' := (le_abs_self (Real.exp (40*r)-1)).trans h
    rw [abs_of_nonneg (by positivity : 0 ≤ 40*r)] at h'
    norm_num at hr' ⊢
    linarith
  have hleft := mul_le_mul (mul_le_mul h80 hA' hA (by positivity))
      hratio (div_nonneg hL hdpos.le) (by positivity)
  have hright := mul_le_mul (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 3)) h40
       (Real.exp_pos _).le (by positivity)
  norm_num at hleft hright ⊢
  linarith

/-- Same strict branching gain, allowing a small loss in each projected
spherical area estimate. This facilitates a proof by finite annuli. -/
theorem branching_with_area_slack (P : ℝ) (hp : 3 ≤ P) :
    1+(2:ℝ)^(-13:ℤ) <
      Real.exp (-(2:ℝ)^(-20:ℤ)) /
      (4*(1+(2:ℝ)^(-20:ℤ))^2) *
      (4-P*(4/5+3*(2:ℝ)^(-22:ℤ))^2
       + (4/5)*(4/5*P-(2:ℝ)^(-15:ℤ))
       + (4/5)*(3/10*P-(2:ℝ)^(-15:ℤ))*(2:ℝ)^(-10:ℤ)
       -(2:ℝ)^(-100:ℤ)) := by
  have he := Real.add_one_le_exp (-(2:ℝ)^(-20:ℤ))
  have hb : 0 ≤ (4-P*(4/5+3*(2:ℝ)^(-22:ℤ))^2
       + (4/5)*(4/5*P-(2:ℝ)^(-15:ℤ))
       + (4/5)*(3/10*P-(2:ℝ)^(-15:ℤ))*(2:ℝ)^(-10:ℤ)
       -(2:ℝ)^(-100:ℤ)) := by
    norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_right he hb
  norm_num at hmul ⊢
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by norm_num)).2
  linarith

/-- Crude grid-index cardinality and a conservative arrangement line count. -/
theorem finite_arrangement_count (N M : ℕ)
    (hN : N ≤ (2^26+1)^2) (hM : M ≤ N^2+N+4) : N < 2^54 ∧ M < 2^110 := by
  have hn : N < 2^54 := lt_of_le_of_lt hN (by norm_num)
  have hn' : N^2+N+4 ≤ (2^54:ℕ)^2+2^54+4 := by gcongr
  exact ⟨hn,lt_of_le_of_lt (hM.trans hn') (by norm_num)⟩

/-- The conservative union bound for all boundary-clearance strips. -/
theorem strip_loss_bound (M : ℕ) (hM : M < 2^110) :
    (5/3:ℝ)*8*110*(2:ℝ)^12*(2:ℝ)^(-256:ℤ)*(M:ℝ) < (2:ℝ)^(-100:ℤ) := by
  have hm : (M:ℝ) < (2:ℝ)^110 := by exact_mod_cast hM
  calc
    _ < (5/3:ℝ)*8*110*(2:ℝ)^12*(2:ℝ)^(-256:ℤ)*(2:ℝ)^110 :=
       mul_lt_mul_of_pos_left hm (by positivity)
    _ < _ := by norm_num

end
end HardySphereCertificate

#print axioms HardySphereCertificate.corner_saving
#print axioms HardySphereCertificate.branching_arithmetic
#print axioms HardySphereCertificate.branching_pi
#print axioms HardySphereCertificate.log_branching_premium

#print axioms HardySphereCertificate.effective_transport_bound

#print axioms HardySphereCertificate.branching_with_area_slack

#print axioms HardySphereCertificate.finite_arrangement_count
#print axioms HardySphereCertificate.strip_loss_bound

end AvkhadievHardyProblem8
