module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Antichain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
namespace Occupancy
noncomputable section

/-- Abstract averaging step. Slices may condition on an infinite independent
tail, positive exponents and activation flags. The only required probability
facts are the usual law of total expectation and that the number of activated
fair bits tends to infinity in probability. -/
theorem atom_zero_from_slices {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (slice : ℕ → Ω → ℝ) (active : ℕ → Ω → ℕ)
    (hI : ∀ n, Integrable (slice n) μ)
    (hMass : ∀ n, ∫ ω, slice n ω ∂μ = p)
    (hbound : ∀ n ω, slice n ω ≤ 1)
    (hS : ∀ n m ω, 2*m ≤ active n ω → slice n ω ≤ centralRate m)
    (hMeas : ∀ n k, MeasurableSet {ω | active n ω < k})
    (hGrow : ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ n, μ.real {ω | active n ω < k}<ε) : p=0 := by
  by_contra hn
  have hp0 : 0<p := lt_of_le_of_ne hp (Ne.symm hn)
  obtain ⟨m,hm⟩ := centralRate_small (p/3) (by positivity)
  have hsmall := hm m le_rfl
  obtain ⟨n,hn⟩ := hGrow (2*m) (p/3) (by positivity)
  let B : Set Ω := {ω | active n ω<2*m}
  have hB : MeasurableSet B := hMeas n (2*m)
  let g : Ω→ℝ := fun ω=>centralRate m+B.indicator (fun _=>1) ω
  have hge : ∀ ω,slice n ω≤g ω := by
    intro ω
    by_cases h : ω∈B
    · simp [g,h]
      linarith [hbound n ω,centralRate_nonneg m]
    · have hact : 2*m≤active n ω := by simpa [B] using h
      simpa [g,h] using hS n m ω hact
  have hgin : Integrable g μ := (integrable_const _).add ((integrable_const _).indicator hB)
  have hInt := integral_mono (hI n) hgin hge
  have hVal : (∫ ω,g ω ∂μ)=centralRate m+μ.real B := by
    rw [show (g : Ω→ℝ)=(fun ω=>centralRate m+B.indicator (fun _=>1) ω) from rfl,integral_add (integrable_const _) ((integrable_const _).indicator hB),
      integral_indicator hB,setIntegral_const,integral_const]
    simp [measureReal_def]
  rw [hMass,hVal] at hInt
  change μ.real B<p/3 at hn
  linarith

#print axioms atom_zero_from_slices
end
end Occupancy
