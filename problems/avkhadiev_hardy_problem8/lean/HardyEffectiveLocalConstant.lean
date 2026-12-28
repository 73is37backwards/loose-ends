module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveTransportConstants
public import problems.avkhadiev_hardy_problem8.lean.HardyMovingBall
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open MeasureTheory Metric
namespace HardyEffectiveLocalConstant
noncomputable section
open HardyEffectiveFinal
theorem unit_ball_volume_lower :
    1 ≤ (volume (closedBall (0:EuclideanSpace ℝ (Fin 3)) 1)).toReal := by
  have hp := Real.sin_lt (show 0 < Real.pi / 6 by positivity)
  rw [Real.sin_pi_div_six] at hp
  rw [EuclideanSpace.volume_closedBall_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (show 0 ≤ Real.pi*4/3 by positivity)]
  linarith

theorem actual_local_constant_bound :
    HardyMovingBall.localConstant alpha ≤ 4*alpha^(-3:ℤ) := by
  have ha : 0 < alpha := by unfold alpha; positivity
  have ha' : alpha < 1 := by unfold alpha; norm_num
  have hv := unit_ball_volume_lower
  have hv0 : 0 < (volume (closedBall (0:EuclideanSpace ℝ (Fin 3)) 1)).toReal := by linarith
  unfold HardyMovingBall.localConstant
  rw [zpow_neg, show alpha^(3:ℤ)=alpha^(3:ℕ) by norm_num]
  apply (div_le_iff₀ (mul_pos (pow_pos ha 3) hv0)).2
  have hsq : (1+alpha)^2 ≤ 4 := by nlinarith
  have heq : 4*(alpha^3)⁻¹*(alpha^3*(volume (closedBall (0:EuclideanSpace ℝ (Fin 3)) 1)).toReal)
      = 4*(volume (closedBall (0:EuclideanSpace ℝ (Fin 3)) 1)).toReal := by
    field_simp [ha.ne']
  rw [heq]
  linarith

#print axioms unit_ball_volume_lower
#print axioms actual_local_constant_bound
end
end HardyEffectiveLocalConstant

end AvkhadievHardyProblem8
