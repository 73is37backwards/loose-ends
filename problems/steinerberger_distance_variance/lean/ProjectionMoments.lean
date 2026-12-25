module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open Real MeasureTheory intervalIntegral Set
namespace DistanceVariance.ProjectionMoments

/-- Substitution z = sin x in the projected four-dimensional spherical law. -/
theorem sphere_moment_integral (k : ℕ) :
    (∫ z in (-1:ℝ)..1, (Real.sqrt (1-z^2))^(k+1)) =
      ∫ x in (-(π/2))..(π/2), Real.cos x^(k+2) := by
  calc
    _ = ∫ z in Real.sin (-(π/2))..Real.sin (π/2), (Real.sqrt (1-z^2))^(k+1) := by
      rw [Real.sin_neg, Real.sin_pi_div_two]
    _ = ∫ x in (-(π/2))..(π/2), (Real.sqrt (1-Real.sin x^2))^(k+1)*Real.cos x :=
      (integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x) continuousOn_cos
          (by fun_prop)).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le (neg_le_self (le_of_lt (half_pos Real.pi_pos))), Set.mem_Ioc] at hx
      rw [← Real.cos_eq_sqrt_one_sub_sin_sq hx.1.le hx.2, ← pow_succ]

theorem sphere_norm : (2/π)*(∫ z in (-1:ℝ)..1, Real.sqrt (1-z^2)) = 1 := by
  have h := sphere_moment_integral 0
  norm_num [integral_cos_sq, Real.sin_pi_div_two, Real.cos_pi_div_two] at h
  rw [h]; field_simp [Real.pi_ne_zero]

theorem sphere_U : (2/π)*(∫ z in (-1:ℝ)..1, (Real.sqrt (1-z^2))^2) = 8/(3*π) := by
  rw [sphere_moment_integral 1]
  norm_num [integral_cos_pow_three, Real.sin_pi_div_two]
  ring

theorem sphere_U2 : (2/π)*(∫ z in (-1:ℝ)..1, (Real.sqrt (1-z^2))^3) = 3/4 := by
  rw [sphere_moment_integral 2]
  have h := @integral_cos_pow (-(π/2)) (π/2) 2
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two, integral_cos_sq] at h
  rw [h]; field_simp [Real.pi_ne_zero]

theorem sphere_U4 : (2/π)*(∫ z in (-1:ℝ)..1, (Real.sqrt (1-z^2))^5) = 5/8 := by
  rw [sphere_moment_integral 4]
  have h := @integral_cos_pow (-(π/2)) (π/2) 4
  have h' := @integral_cos_pow (-(π/2)) (π/2) 2
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two, integral_cos_sq] at h h'
  rw [h,h']; field_simp [Real.pi_ne_zero]; ring

theorem projected_ball_norm : (∫ s in (0:ℝ)..1, s^2*Real.sqrt (1-s^2)) = π/16 := by
  calc
    _ = ∫ s in Real.sin 0..Real.sin (π/2), s^2*Real.sqrt (1-s^2) := by simp
    _ = ∫ x in (0:ℝ)..(π/2), Real.sin x^2*Real.sqrt (1-Real.sin x^2)*Real.cos x :=
      (integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x) continuousOn_cos (by fun_prop)).symm
    _ = ∫ x in (0:ℝ)..(π/2), Real.sin x^2*Real.cos x^2 := by
      refine integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le (half_pos Real.pi_pos).le, Set.mem_Ioc] at hx
      rw [← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [Real.pi_pos,hx.1]) hx.2]
      ring
    _ = π/16 := by rw [integral_sin_sq_mul_cos_sq]; norm_num [Real.sin_pi, Real.sin_two_pi]; rw [show 4*(π/2)=2*π by ring, Real.sin_two_pi]; ring

theorem projected_ball_inverse : (16/π)*(∫ s in (0:ℝ)..1, s*Real.sqrt (1-s^2)) = 16/(3*π) := by
  have h : (∫ s in (0:ℝ)..1, s*Real.sqrt (1-s^2)) = 1/3 := by
    calc
      _ = ∫ s in Real.sin 0..Real.sin (π/2), s*Real.sqrt (1-s^2) := by simp
      _ = ∫ x in (0:ℝ)..(π/2), Real.sin x*Real.sqrt (1-Real.sin x^2)*Real.cos x :=
        (integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x) continuousOn_cos (by fun_prop)).symm
      _ = ∫ x in (0:ℝ)..(π/2), Real.sin x*Real.cos x^2 := by
        refine integral_congr_ae (ae_of_all _ fun x hx => ?_)
        rw [uIoc_of_le (half_pos Real.pi_pos).le, Set.mem_Ioc] at hx
        rw [← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [Real.pi_pos,hx.1]) hx.2]
        ring
      _ = 1/3 := by simp
  rw [h]; ring

#print axioms sphere_U
#print axioms sphere_U2
#print axioms sphere_U4
#print axioms sphere_norm
#print axioms projected_ball_norm
#print axioms projected_ball_inverse
end DistanceVariance.ProjectionMoments
