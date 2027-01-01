module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

open Polynomial Metric

namespace MarkovGap

/-- Analytic iterated derivatives agree with formal polynomial derivatives. -/
theorem iteratedDeriv_eval (F : ℂ[X]) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => F.eval z) =
      fun z => ((Polynomial.derivative^[j]) F).eval z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

/-- Cauchy's coefficient estimate on a circle centered at the origin. -/
theorem coeff_bound_of_circle {F : ℂ[X]} {a M : ℝ} (ha : 0 < a) (_hM : 0 ≤ M)
    (h : ∀ w : ℂ, ‖w‖ = a → ‖F.eval w‖ ≤ M) (j : ℕ) :
    ‖F.coeff j‖ ≤ M / a^j := by
  have hh : ∀ z ∈ sphere (0:ℂ) a, ‖F.eval z‖ ≤ M := by
    intro z hz
    apply h
    simpa [mem_sphere_iff_norm] using hz
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j ha
    F.differentiable.diffContOnCl hh
  rw [iteratedDeriv_eval] at hc
  change ‖((Polynomial.derivative^[j]) F).eval 0‖ ≤ (j.factorial:ℝ)*M/a^j at hc
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul] at hc
  have hp : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    (j.factorial:ℝ) * ‖F.coeff j‖ ≤ (j.factorial:ℝ) * M / a^j := hc
    _ = (j.factorial:ℝ) * (M / a^j) := by ring

end MarkovGap
