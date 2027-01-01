module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section

open scoped ENNReal InnerProductSpace
open Set MeasureTheory

namespace KPZ

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (n : ℕ) (r : ℝ) : Set (E n) :=
  {x | ∀ i, |x i| ≤ r}

noncomputable def ball (n : ℕ) (r : ℝ) : Set (E n) :=
  Metric.closedBall 0 r

noncomputable def plane {n : ℕ} (u : E n) : Submodule ℝ (E n) :=
  (ℝ ∙ u)ᗮ

noncomputable def mass {n : ℕ} (f : E n → ℝ) (A : Set (E n)) : ℝ≥0∞ :=
  ∫⁻ x in A, ENNReal.ofReal (f x)

noncomputable def sectionMass {n : ℕ} (f : E n → ℝ) (A : Set (E n)) (u : E n) : ℝ≥0∞ :=
  ∫⁻ x : plane u in Subtype.val ⁻¹' A, ENNReal.ofReal (f (x : E n))

def clamp (x : ℝ) : ℝ := min 1 (max 0 x)

def Unconditional {n : ℕ} (f : E n → ℝ) : Prop :=
  ∀ x y, (∀ i, |x i| = |y i|) → f x = f y

def BallCubeSlicing : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ u : E n, ‖u‖ = 1 →
    (volume (Subtype.val ⁻¹' cube n 1 : Set (plane u))) ≤ ENNReal.ofReal (2 ^ n)

theorem clamp_nonneg (x : ℝ) : 0 ≤ clamp x := by
  unfold clamp
  positivity

theorem clamp_le_one (x : ℝ) : clamp x ≤ 1 := min_le_left _ _

theorem clamp_zero {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  simp [clamp, max_eq_left h]

theorem clamp_one {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  rw [clamp, max_eq_right (by linarith), min_eq_left h]

theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

end KPZ
