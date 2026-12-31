module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set MeasureTheory ENNReal

def hdXlimit (x t : ℝ) : ℝ := x * Real.exp (-t)

def hdQlimit (q t : ℝ) : ℝ := 1 + (q-1)*Real.exp (-2*t)

def hdMartX {α : Type*} (x : ℝ) (X : ℝ → α → ℝ) (t : ℝ) (ω : α) : ℝ :=
  Real.exp t * (X t ω - hdXlimit x t)

def hdMartQ {α : Type*} (q : ℝ) (Q : ℝ → α → ℝ) (t : ℝ) (ω : α) : ℝ :=
  Real.exp (2*t) * (Q t ω - hdQlimit q t)

/-- Classical OU process inputs used here: the scaled axial and radial-square
coordinate paths, their exact Gaussian terminal second moments, and the
standard L² maximal inequality for the two exponential martingales.
The transverse dimension is d+1, and q is the initial squared scaled radius. -/
structure HDProcess {α : Type*} [MeasurableSpace α] (d : ℕ)
    (μ : Measure α) (x q : ℝ) where
  X : ℝ → α → ℝ
  Q : ℝ → α → ℝ
  intMS : ∀ T : ℝ, 0 ≤ T → Integrable (fun ω => hdMartX x X T ω ^ 2) μ
  intMZ : ∀ T : ℝ, 0 ≤ T → Integrable (fun ω => hdMartQ q Q T ω ^ 2) μ
  momentMS : ∀ T : ℝ, 0 ≤ T →
    (∫ ω, hdMartX x X T ω ^ 2 ∂μ) = (Real.exp (2*T)-1)/((d:ℝ)+1)
  momentMZ : ∀ T : ℝ, 0 ≤ T →
    (∫ ω, hdMartQ q Q T ω ^ 2 ∂μ) =
      (2*(Real.exp (2*T)-1)^2+4*q*(Real.exp (2*T)-1))/((d:ℝ)+1)
  doobMS : ∀ T δ : ℝ, 0 ≤ T → 0 < δ →
    μ.real {ω | ∃ t ∈ Icc 0 T, δ ≤ |hdMartX x X t ω|} ≤
      4*(∫ ω, hdMartX x X T ω ^ 2 ∂μ)/δ^2
  doobMZ : ∀ T δ : ℝ, 0 ≤ T → 0 < δ →
    μ.real {ω | ∃ t ∈ Icc 0 T, δ ≤ |hdMartQ q Q t ω|} ≤
      4*(∫ ω, hdMartQ q Q T ω ^ 2 ∂μ)/δ^2

variable {α : Type*} [MeasurableSpace α] {d : ℕ} {μ : Measure α}
variable {x q : ℝ}

def hdGood (P : HDProcess d μ x q) (T δ : ℝ) : Set α :=
  {ω | ∀ t ∈ Icc 0 T,
    |P.X t ω - hdXlimit x t| ≤ δ ∧ |P.Q t ω - hdQlimit q t| ≤ δ}

/-- Joint finite-time concentration derived by the two scalar martingale
maximal inequalities, not assumed as an input. -/
theorem hd_bad_probability (P : HDProcess d μ x q) [IsProbabilityMeasure μ]
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) :
    μ.real (hdGood P T δ)ᶜ ≤
     4*((∫ ω, hdMartX x P.X T ω ^ 2 ∂μ) +
        (∫ ω, hdMartQ q P.Q T ω ^ 2 ∂μ))/δ^2 := by
  let A : Set α := {ω | ∃ t ∈ Icc 0 T, δ ≤ |hdMartX x P.X t ω|}
  let B : Set α := {ω | ∃ t ∈ Icc 0 T, δ ≤ |hdMartQ q P.Q t ω|}
  have hsub : (hdGood P T δ)ᶜ ⊆ A ∪ B := by
    intro ω hω
    change ¬ (∀ t ∈ Icc 0 T, _ ∧ _) at hω
    push Not at hω
    obtain ⟨t, ht, hbad⟩ := hω
    by_cases hx : |P.X t ω - hdXlimit x t| ≤ δ
    · right
      have hz := hbad hx
      refine ⟨t, ht, ?_⟩
      unfold hdMartQ
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have hExp : 1 ≤ Real.exp (2*t) := by
        simpa using Real.exp_le_exp.mpr (show 0≤2*t by linarith [ht.1])
      calc
        δ ≤ |P.Q t ω-hdQlimit q t| := hz.le
        _ ≤ Real.exp (2*t) * |P.Q t ω-hdQlimit q t| := by
          simpa using mul_le_mul_of_nonneg_right hExp (abs_nonneg _)
    · left
      refine ⟨t, ht, ?_⟩
      unfold hdMartX
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have hExp : 1 ≤ Real.exp t := by simpa using Real.exp_le_exp.mpr ht.1
      calc
        δ ≤ |P.X t ω-hdXlimit x t| := (lt_of_not_ge hx).le
        _ ≤ Real.exp t * |P.X t ω-hdXlimit x t| := by
          simpa using mul_le_mul_of_nonneg_right hExp (abs_nonneg _)
  have h1 := P.doobMS T δ hT hδ
  have h2 := P.doobMZ T δ hT hδ
  calc
    _ ≤ μ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := measureReal_union_le _ _
    _ ≤ _ := by
      change μ.real A ≤ _ at h1
      change μ.real B ≤ _ at h2
      calc
        _ ≤ _ + _ := add_le_add h1 h2
        _ = _ := by ring


end OrnsteinUhlenbeckTorsion
