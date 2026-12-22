module

public import problems.pure_sparse_gapsets_growth.lean.DominantAsymptotic

@[expose] public section

open Real Filter
open scoped Topology
namespace GapsetGrowth

/-- Assembly from the non-singleton remainder. All constants are explicit;
the main analytic limit is separated from the combinatorial counting. -/
theorem total_error_of_remainder_bound (g : ℕ→ℕ) (C : ℝ)
    (_hC : 0≤C)
    (h : ∀ n, |(g n:ℝ)-(singletonCoeff n:ℝ)| ≤ C*(50/21:ℝ)^n) :
    ∀ n, |(g n:ℝ)-alpha^n/Real.sqrt 2|≤(C+2)*(50/21:ℝ)^n := by
  intro n
  have hh := abs_sub_le (g n:ℝ) (singletonCoeff n:ℝ) (alpha^n/Real.sqrt 2)
  have he := singletonCoeff_error n
  have hp : (2:ℝ)^n≤(50/21:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith [h n]

theorem total_limit_of_remainder_bound (g : ℕ→ℕ) (C : ℝ)
    (_hC : 0≤C)
    (h : ∀ n, |(g n:ℝ)-(singletonCoeff n:ℝ)| ≤ C*(50/21:ℝ)^n) :
    Tendsto (fun n => (g n:ℝ)/alpha^n) atTop (𝓝 (1/Real.sqrt 2)) := by
  have hα : 0 < alpha := by linarith [alpha_gt_two]
  have hρ : |(50/21:ℝ)/alpha|<1 := by
    rw [abs_of_pos (by positivity),div_lt_one hα]
    unfold alpha
    have hh : (29/21:ℝ)<Real.sqrt 2 := by nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
    linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ).const_mul C
  have hd : Tendsto (fun n : ℕ => (g n:ℝ)/alpha^n-(singletonCoeff n:ℝ)/alpha^n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (g:=fun n => C*((50/21:ℝ)/alpha)^n)
    · intro n
      rw [Real.norm_eq_abs,←sub_div,abs_div,abs_of_pos (pow_pos hα _),div_pow,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (h n) (by positivity)
    · simpa using ht
  have hs := hd.add tendsto_singletonCoeff_div_alpha_pow
  simpa using hs

#print axioms total_error_of_remainder_bound
#print axioms total_limit_of_remainder_bound
end GapsetGrowth
