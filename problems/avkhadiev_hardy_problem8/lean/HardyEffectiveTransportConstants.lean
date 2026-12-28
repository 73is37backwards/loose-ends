module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveFinal
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
namespace HardyEffectiveTransportConstants
noncomputable section
open HardyEffectiveFinal
set_option maxRecDepth 20000

/-- The actual local averaging constant is at most 4 α⁻³, because the
unit cube of side one lies inside the unit Euclidean ball. This lemma
only turns that geometric bound into a generous exponential constant. -/
theorem local_constant_exp (C : ℝ) (hC : C ≤ 4*alpha^(-3:ℤ)) :
    C ≤ Real.exp 100 := by
  have hh : 4*alpha^(-3:ℤ) ≤ Real.exp 100 := by
    unfold alpha
    norm_num
    have hex : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      (316912650057057350374175801344:ℝ) = 2^98 := by norm_num
      _ ≤ (Real.exp 1)^98 := pow_le_pow_left₀ (by norm_num) hex _
      _ = Real.exp 98 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
  exact hC.trans hh

theorem D_large : 1000 ≤ D := by
  unfold D
  calc
    (1000:ℝ) ≤ 2^10 := by norm_num
    _ ≤ 2^580 := pow_le_pow_right₀ (by norm_num) (by decide)

theorem edge_factor_bound (C : ℝ) (hC : C ≤ 4*alpha^(-3:ℤ)) :
    C * Real.exp 180 * Real.exp (20*181) ≤ Real.exp (40*D) := by
  have h := local_constant_exp C hC
  calc
    _ ≤ Real.exp 100*Real.exp 180*Real.exp (20*181) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (100+180+20*181) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [D_large])

theorem covering_factor_bound (C : ℝ) (hC : C ≤ 4*alpha^(-3:ℤ)) :
    Real.exp (6*(D+1))*C*Real.exp (D+1)*Real.exp (20*(D+3)) ≤ Real.exp (40*D) := by
  have hh : 0 ≤ Real.exp (6*(D+1)) := (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (6*(D+1))*Real.exp 100*Real.exp (D+1)*Real.exp (20*(D+3)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (local_constant_exp C hC) hh) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (6*(D+1)+100+(D+1)+20*(D+3)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [D_large])

theorem sampling_factor_bound : Real.exp (6*(D+1)) ≤ Real.exp (40*D) :=
  Real.exp_le_exp.mpr (by linarith [D_large])

theorem coefficient_root (p a C : ℝ) (hp : 0 < p) (ha : 0 ≤ a)
    (hC0 : 0 ≤ C) (hC : C ≤ Real.exp (40*D)) :
    (a^p*C)^(1/p) ≤ a*E p := by
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) hC0, ← Real.rpow_mul ha, show p*(1/p)=1 by field_simp, Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ ha
  have h := Real.rpow_le_rpow hC0 hC (by positivity : 0 ≤ 1/p)
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h
  convert h using 1
  unfold E
  ring

theorem cover_length_factor (p : ℝ) (hp : 0 < p) :
    A*(D+1)*E p + 1 ≤ 3*D*E p := by
  have hE : 1 ≤ E p := by unfold E; exact Real.one_le_exp (by unfold D; positivity)
  have hA : A ≤ 2 := by unfold A alpha; norm_num
  have hD1 : 0 ≤ D+1 := by linarith [D_large]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hD1) (show 0 ≤ E p by linarith)
  have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ D-2 by linarith [D_large]) (show 0 ≤ E p by linarith)
  nlinarith only [h,h1,hE]

#print axioms local_constant_exp
#print axioms D_large
#print axioms edge_factor_bound
#print axioms covering_factor_bound
#print axioms sampling_factor_bound
#print axioms coefficient_root
#print axioms cover_length_factor
end
end HardyEffectiveTransportConstants

end AvkhadievHardyProblem8
