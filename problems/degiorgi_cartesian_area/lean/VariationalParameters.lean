module

public import problems.degiorgi_cartesian_area.lean.AreaSupportExistence

@[expose] public section

namespace DeGiorgiCartesian

open scoped NNReal

/-- All perturbation thresholds are fixed from dimension and uniform analytic
constants, before the ball, data and smoothing parameter. -/
theorem choose_perturbation (n : ℕ) {C_N C_G : ℝ} (hN : 0 ≤ C_N) (hG : 0 ≤ C_G) :
    ∃ η : NNReal, 0 < η ∧ (η : ℝ) < 1 ∧
      C_N * ((n:ℝ)*η) ≤ 1/2 ∧ C_G * ((n:ℝ)*η) ≤ 1/4 ∧ (n:ℝ)*η ≤ 1 := by
  let T := 4 * (C_N+C_G+1) * ((n:ℝ)+1)
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let η : NNReal := ⟨1/T, (one_div_pos.mpr hT).le⟩
  have hη : (η:ℝ) = 1/T := rfl
  have hT4 : 4 ≤ T := by
    calc 4 = 4*1*1 := by ring
      _ ≤ 4*(C_N+C_G+1)*((n:ℝ)+1) := by gcongr <;> linarith
  have hT_N : 4*C_N*(n:ℝ) ≤ T := by
    dsimp [T]
    gcongr <;> linarith
  have hT_G : 4*C_G*(n:ℝ) ≤ T := by
    dsimp [T]
    gcongr <;> linarith
  have hT_n : (n:ℝ) ≤ T := by
    calc (n:ℝ) = 1 * 1 * n := by ring
      _ ≤ 4*(C_N+C_G+1)*((n:ℝ)+1) := by gcongr <;> linarith
  refine ⟨η,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (one_div_pos.mpr hT : 0 < (η:ℝ))
  · rw [hη]
    exact (div_lt_iff₀ hT).2 (by linarith)
  · rw [hη]
    have h : C_N*((n:ℝ)*(1/T)) = (C_N*(n:ℝ))/T := by ring
    rw [h]
    apply (div_le_iff₀ hT).2
    linarith
  · rw [hη]
    have h : C_G*((n:ℝ)*(1/T)) = (C_G*(n:ℝ))/T := by ring
    rw [h]
    apply (div_le_iff₀ hT).2
    linarith
  · rw [hη, mul_one_div]
    exact (div_le_one hT).2 hT_n

/-- Choose a source-data amplitude that leaves a strict gradient margin even
when the original datum is at the allowed threshold. -/
theorem choose_amplitude {b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    ∃ σ > 0, K * Real.sqrt σ < b := by
  let σ := (b/(2*K))^2
  have hq : 0 < b/(2*K) := by positivity
  have hσ : 0 < σ := pow_pos hq 2
  refine ⟨σ,hσ,?_⟩
  dsimp [σ]
  rw [Real.sqrt_sq hq.le]
  have h : K*(b/(2*K)) = b/2 := by field_simp
  rw [h]
  linarith

end DeGiorgiCartesian
