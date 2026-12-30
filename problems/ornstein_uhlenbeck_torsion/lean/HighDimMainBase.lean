module
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimGeometry
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set MeasureTheory
open scoped ENNReal

/-- Ordinary coordinate directions in the Euclidean coordinate decomposition. -/
def hdAxial (d : ℕ) : HDPoint d := (1,0)
def hdRadial (d : ℕ) (i : Fin (d+1)) : HDPoint d :=
  (0, EuclideanSpace.single i (1:ℝ))

/-- The derivative of order n along the affine line through p in direction v. -/
def hdJet {d : ℕ} (n : ℕ) (u : HDPoint d → ℝ) (p v : HDPoint d) : ℝ :=
  iteratedDeriv n (fun t : ℝ => u (p+t • v)) 0

/-- The actual generator Δ−z·∇ in the d+2 Euclidean coordinates of the problem. -/
def hdOU {d : ℕ} (u : HDPoint d → ℝ) (p : HDPoint d) : ℝ :=
  hdJet 2 u p (hdAxial d) - p.1*hdJet 1 u p (hdAxial d) +
    ∑ i : Fin (d+1), (hdJet 2 u p (hdRadial d i) - p.2 i * hdJet 1 u p (hdRadial d i))

/-- The positive Dirichlet torsion of −Δ+z·∇, as in Nguyen–Stancu (2026), equation 1.
The function is only required to be C² in the open domain and continuous up to its boundary. -/
structure HDOUPositiveTorsion {d : ℕ} (D : Set (HDPoint d)) (u : HDPoint d → ℝ) : Prop where
  continuous : ContinuousOn u (closure D)
  smooth : ContDiffOn ℝ 2 u D
  equation : ∀ p ∈ D, hdOU u p = -1
  positive : ∀ p ∈ D, 0 < u p
  boundary : ∀ p ∈ frontier D, u p = 0

/-- The OU process starting at p has the explicit linear form
e^(−t) p plus the centered stochastic convolution of sqrt(2)dB.
The noise path is supplied by the standard OU probabilistic input. -/
def ouPath {α : Type*} (d : ℕ) (noise : ℝ → α → HDPoint d)
    (p : HDPoint d) (t : ℝ) (ω : α) : HDPoint d :=
  Real.exp (-t) • p + noise t ω

/-- First exit from an actual Euclidean domain, including the value infinity. -/
def euclideanExit {α : Type*} {d : ℕ} (D : Set (HDPoint d))
    (path : ℝ → α → HDPoint d) (ω : α) : ℝ≥0∞ :=
  sInf {t | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧ path s ω ∉ D}

/-- Standard classical input, not a new estimate: existence of positive OU torsion
on bounded convex domains (Nguyen–Stancu, §2.1, referencing Gilbarg–Trudinger),
and its expression as the expected first exit time of the supplied OU process.
The latter follows by applying the ordinary stopped Dynkin formula
(Øksendal, Stochastic Differential Equations, 5th ed., Theorem 7.4.1)
on compact interior exhaustions and bounded stopping times, then using
continuity at the boundary, bounded convergence, and integrability of the exit time.
The premise applies to every bounded nonempty open convex domain, not only the
particular cones or the three witness points. -/
def HDClassicalRepresentation {α : Type*} [MeasurableSpace α] (d : ℕ)
    (μ : Measure α) (noise : ℝ → α → HDPoint d) : Prop :=
  ∀ D : Set (HDPoint d), IsOpen D → Convex ℝ D → Bornology.IsBounded D → D.Nonempty →
    ∃ u : HDPoint d → ℝ, HDOUPositiveTorsion D u ∧
      ∀ p ∈ D, u p = (∫⁻ ω, euclideanExit D (ouPath d noise p) ω ∂μ).toReal


end OrnsteinUhlenbeckTorsion
