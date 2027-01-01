module

public import problems.kpz_busemann_petty_ovr.lean.Basic

@[expose] public section

open scoped ENNReal BigOperators InnerProductSpace
open Set MeasureTheory

namespace KPZ

noncomputable def high (n : ℕ) (x : E n) : ℝ :=
  (1 / (2 : ℝ)^n) * (∏ i : Fin n, clamp (4 * (n : ℝ) * (1 - |x i|))) *
    clamp (‖x‖ - 3)

theorem high_nonneg {n : ℕ} (x : E n) : 0 ≤ high n x := by
  unfold high
  exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => clamp_nonneg _)))
    (clamp_nonneg _)

theorem high_le {n : ℕ} (x : E n) : high n x ≤ 1 / (2 : ℝ)^n := by
  unfold high
  have hp0 : 0 ≤ ∏ i : Fin n, clamp (4 * (n : ℝ) * (1 - |x i|)) :=
    Finset.prod_nonneg (fun _ _ => clamp_nonneg _)
  have hp1 : (∏ i : Fin n, clamp (4 * (n : ℝ) * (1 - |x i|))) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => clamp_nonneg _) (fun _ _ => clamp_le_one _)
  calc
    _ ≤ (1 / (2 : ℝ)^n) * (∏ i : Fin n, clamp (4 * (n : ℝ) * (1 - |x i|))) :=
      mul_le_of_le_one_right (mul_nonneg (by positivity) hp0) (clamp_le_one _)
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hp1

theorem norm_eq_of_abs_eq {n : ℕ} {x y : E n} (h : ∀ i, |x i| = |y i|) : ‖x‖ = ‖y‖ := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs]
  simp_rw [h]

theorem high_unconditional (n : ℕ) : Unconditional (high n) := by
  intro x y h
  unfold high
  simp_rw [h, norm_eq_of_abs_eq h]

theorem high_continuous (n : ℕ) : Continuous (high n) := by
  unfold high
  have hc : ∀ i : Fin n, Continuous (fun x : E n => clamp (4 * (n : ℝ) * (1 - |x i|))) := by
    intro i
    exact continuous_clamp.comp (continuous_const.mul (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).abs))
  exact (continuous_const.mul (continuous_finsetProd _ (fun i _ => hc i))).mul
    (continuous_clamp.comp (continuous_norm.sub continuous_const))

theorem high_zero_on_ball {n : ℕ} {x : E n} (hx : x ∈ ball n 3) : high n x = 0 := by
  have hnorm : ‖x‖ ≤ 3 := by simpa [ball, Metric.mem_closedBall, dist_zero_right] using hx
  unfold high
  rw [clamp_zero (sub_nonpos.mpr hnorm), mul_zero]

theorem high_zero_off_cube {n : ℕ} {x : E n} (hx : x ∉ cube n 1) : high n x = 0 := by
  simp only [cube, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨i, hi⟩ := hx
  have hz : clamp (4 * (n : ℝ) * (1 - |x i|)) = 0 :=
    clamp_zero (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  unfold high
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
  ring

theorem high_plateau {n : ℕ} (hn : 0 < n) {x : E n}
    (hx : x ∈ cube n (1 - 1/(4*(n:ℝ)))) (hb : x ∉ ball n 4) :
    high n x = 1/(2:ℝ)^n := by
  have hp : ∀ i : Fin n, clamp (4 * (n : ℝ) * (1 - |x i|)) = 1 := by
    intro i
    apply clamp_one
    have hi := hx i
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hm := (div_le_iff₀ (by positivity : 0 < 4 * (n : ℝ))).mp
      (show 1 - |x i| ≥ 1/(4*(n:ℝ)) by linarith)
    nlinarith
  have hnorm : 4 < ‖x‖ := by simpa [ball, Metric.mem_closedBall, dist_zero_right, not_le] using hb
  unfold high
  simp [hp, clamp_one (show 1 ≤ ‖x‖ - 3 by linarith)]

theorem measurableSet_cube (n : ℕ) (r : ℝ) : MeasurableSet (cube n r) := by
  have he : cube n r = ⋂ i : Fin n, {x : E n | |x i| ≤ r} := by ext x; simp [cube]
  rw [he]
  exact MeasurableSet.iInter (fun i => (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).abs continuous_const).measurableSet)

theorem section_high_le_one (hs : BallCubeSlicing) {n : ℕ} (hn : 2 ≤ n) {u : E n}
    (hu : ‖u‖ = 1) : sectionMass (high n) (cube n 1) u ≤ 1 := by
  unfold sectionMass
  calc
    _ ≤ ∫⁻ _ : plane u in Subtype.val ⁻¹' cube n 1, ENNReal.ofReal (1/(2:ℝ)^n) :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (high_le (x : E n)))
    _ = ENNReal.ofReal (1/(2:ℝ)^n) * volume (Subtype.val ⁻¹' cube n 1 : Set (plane u)) :=
      setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (1/(2:ℝ)^n) * ENNReal.ofReal (2^n) :=
      by gcongr; exact hs n hn u hu
    _ = 1 := by rw [← ENNReal.ofReal_mul (by positivity)]; simp

end KPZ
