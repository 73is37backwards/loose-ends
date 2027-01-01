module
public import problems.kpz_busemann_petty_ovr.lean.LowGeom
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open scoped ENNReal InnerProductSpace BigOperators
open Set MeasureTheory

namespace KPZ

noncomputable def lowTotal {n : ℕ} (x : E n) : ℝ :=
  ∑ i : Fin n, lowPair i x

noncomputable def lowScaled {n : ℕ} (k : ℝ) (x : E n) : ℝ :=
  k * lowTotal x

theorem lowPair_nonneg {n : ℕ} (i : Fin n) (x : E n) : 0 ≤ lowPair i x :=
  add_nonneg (lowBump_nonneg _ _) (lowBump_nonneg _ _)

theorem lowPair_continuous {n : ℕ} (i : Fin n) : Continuous (lowPair i) :=
  (lowBump_continuous _).add (lowBump_continuous _)

theorem lowScaled_continuous {n : ℕ} (k : ℝ) : Continuous (lowScaled (n:=n) k) := by
  apply continuous_const.mul
  exact continuous_finsetSum _ (fun i _ => lowPair_continuous i)

theorem lowScaled_nonneg {n : ℕ} {k : ℝ} (hk : 0≤k) (x : E n) :
    0 ≤ lowScaled k x :=
  mul_nonneg hk (Finset.sum_nonneg fun i _ => lowPair_nonneg i x)

theorem lowScaled_unconditional {n : ℕ} (k : ℝ) : Unconditional (lowScaled (n:=n) k) := by
  intro x y heq
  unfold lowScaled lowTotal
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact lowPair_unconditional i x y heq

theorem lowScaled_cube_zero {n : ℕ} (k : ℝ) {x : E n} (hx : x ∈ cube n 1) :
    lowScaled k x = 0 := by
  unfold lowScaled lowTotal
  have h (i : Fin n) : lowPair i x = 0 := by
    unfold lowPair
    rw [lowBump_cube_zero i 2 (by norm_num) hx,
      lowBump_cube_zero i (-2) (by norm_num) hx, add_zero]
  simp [h]

theorem lowScaled_outside_zero {n : ℕ} (k : ℝ) {x : E n} (hx : x ∉ ball n 3) :
    lowScaled k x = 0 := by
  unfold lowScaled lowTotal
  have h (i : Fin n) : lowPair i x = 0 := by
    unfold lowPair
    rw [lowBump_outside_zero i 2 (by norm_num) hx,
      lowBump_outside_zero i (-2) (by norm_num) hx, add_zero]
  simp [h]

theorem lowBump_integral_upper {n : ℕ} (a : E n) (A : Set (E n)) :
    mass (lowBump a) A ≤ volume (Metric.closedBall a 1) := by
  unfold mass
  calc
    _ ≤ ∫⁻ x : E n, ENNReal.ofReal (lowBump a x) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ∫⁻ x : E n, (Metric.closedBall a 1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Metric.closedBall a 1
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_one.mpr (lowBump_le_one _ _)
      · change ENNReal.ofReal (lowBump a x) ≤ _
        rw [indicator_of_notMem hx, lowBump_zero (by
          simp only [Metric.mem_closedBall, not_le] at hx
          exact hx.le)]
        simp
    _ = _ := by rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]; simp

/-- Linearity of the actual nonnegative Lebesgue integral for the scaled bump sum. -/
theorem lowScaled_lintegral {n : ℕ} {X : Type*} [MeasurableSpace X] (g : X → E n)
    (hg : Measurable g) (μ : Measure X) {k : ℝ} (hk : 0≤k) :
    ∫⁻ x, ENNReal.ofReal (lowScaled k (g x)) ∂μ =
      ENNReal.ofReal k * ∑ i : Fin n,
        ∫⁻ x, ENNReal.ofReal (lowPair i (g x)) ∂μ := by
  simp only [lowScaled, lowTotal, ENNReal.ofReal_mul hk]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => lowPair_nonneg i _)]
  rw [lintegral_const_mul, lintegral_finsetSum]
  · intro i _
    exact (lowPair_continuous i).measurable.comp hg |>.ennreal_ofReal
  · exact Finset.measurable_fun_sum _ (fun i _ =>
      ((lowPair_continuous i).measurable.comp hg).ennreal_ofReal)

theorem lowPair_lintegral {n : ℕ} {X : Type*} [MeasurableSpace X] (g : X → E n)
    (hg : Measurable g) (μ : Measure X) (i : Fin n) :
    ∫⁻ x, ENNReal.ofReal (lowPair i (g x)) ∂μ =
      (∫⁻ x, ENNReal.ofReal (lowBump (lowCenter i 2) (g x)) ∂μ) +
      (∫⁻ x, ENNReal.ofReal (lowBump (lowCenter i (-2)) (g x)) ∂μ) := by
  simp only [lowPair, ENNReal.ofReal_add (lowBump_nonneg _ _) (lowBump_nonneg _ _)]
  rw [lintegral_add_left]
  exact ((lowBump_continuous _).measurable.comp hg).ennreal_ofReal

theorem lowBump_section_lower {n : ℕ} (hn : 40 ≤ n) (u : E n) (hu : ‖u‖=1)
    (i : Fin n) (a : ℝ) (ha : |a|=2) (hi : (u i)^2 ≤ 2/(n : ℝ)) :
    ∃ z : plane u, volume (Metric.closedBall z (1-10/(n : ℝ))) ≤
      sectionMass (lowBump (lowCenter i a)) (ball n 3) u := by
  obtain ⟨z,hz⟩ := low_disk hn u hu i a ha hi
  refine ⟨z, ?_⟩
  let D := Metric.closedBall z (1-10/(n : ℝ))
  have hs : D ⊆ Subtype.val ⁻¹' ball n 3 := by
    intro x hx
    by_contra h
    have h₀ := lowBump_outside_zero i a ha h
    have h₁ := hz x hx
    linarith
  calc
    _ = ∫⁻ x in D, ENNReal.ofReal (lowBump (lowCenter i a) (x : E n)) := by
      rw [setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet (g := fun _ => 1)
        (fun x hx => by rw [hz x hx, ENNReal.ofReal_one])]
      simp
    _ ≤ _ := lintegral_mono_set hs

end KPZ
