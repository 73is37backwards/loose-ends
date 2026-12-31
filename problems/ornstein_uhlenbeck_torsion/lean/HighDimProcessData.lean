module
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimMainBase
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimConcentration
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimGaussianMoments
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω : Type*}

/-- Canonical starting point with axial coordinate `x` and squared radial
coordinate `q`. It is used only when q is nonnegative. -/
def canonicalStart (d : ℕ) (x q : ℝ) : HDPoint d := hdPoint d x (Real.sqrt q)

def canonicalX (d : ℕ) (noise : ℝ → Ω → HDPoint d) (x q : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  scaledX d (ouPath d noise (canonicalStart d x q) t ω)

def canonicalQ (d : ℕ) (noise : ℝ → Ω → HDPoint d) (x q : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  scaledQ d (ouPath d noise (canonicalStart d x q) t ω)

/-- Brownian time change B_(exp(2t)−1), obtained from the OU noise. -/
def brownianAxial (d : ℕ) (noise : ℝ → Ω → HDPoint d) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp t * (noise t ω).1

def brownianRadial (d : ℕ) (noise : ℝ → Ω → HDPoint d) (t : ℝ)
    (i : Fin (d+1)) (ω : Ω) : ℝ := Real.exp t * (noise t ω).2 i

def brownianVariance (t : ℝ) : ℝ := Real.exp (2*t)-1

theorem canonical_start_norm_sq (d : ℕ) (x q : ℝ) (hq : 0 ≤ q) :
    ∑ i : Fin (d+1), (canonicalStart d x q).2 i ^ 2 = ((d:ℝ)+1)*q := by
  rw [← EuclideanSpace.real_norm_sq_eq]
  unfold canonicalStart
  rw [hdPoint_norm d x _ (Real.sqrt_nonneg q), mul_pow, hdScale_sq, Real.sq_sqrt hq]

/-- The axial exponential martingale is exactly a scaled Brownian coordinate. -/
theorem canonical_martX_eq (d : ℕ) (noise : ℝ → Ω → HDPoint d)
    (x q t : ℝ) (ω : Ω) :
    hdMartX x (canonicalX d noise x q) t ω =
      brownianAxial d noise t ω / hdScale d := by
  unfold hdMartX canonicalX hdXlimit brownianAxial scaledX ouPath canonicalStart hdPoint
  change Real.exp t * ((Real.exp (-t)*(hdScale d*x)+(noise t ω).1) /
      hdScale d - x*Real.exp (-t)) = _
  field_simp [hdScale_pos d |>.ne']
  ring

/-- Normalize the transverse path before expanding its squared Euclidean norm. -/
theorem canonical_radial_path_scaled (d : ℕ) (noise : ℝ → Ω → HDPoint d)
    (x q t : ℝ) (ω : Ω) :
    Real.exp t • (ouPath d noise (canonicalStart d x q) t ω).2 =
      (canonicalStart d x q).2 + Real.exp t • (noise t ω).2 := by
  unfold ouPath
  rw [Prod.snd_add, Prod.smul_snd, smul_add, smul_smul, ← Real.exp_add]
  simp

/-- The quadratic exponential martingale is the scaled sum of centered
shifted coordinate squares. No radial moment formula is assumed. -/
theorem canonical_martQ_eq (d : ℕ) (noise : ℝ → Ω → HDPoint d)
    (x q t : ℝ) (ω : Ω) (hq : 0 ≤ q) :
    hdMartQ q (canonicalQ d noise x q) t ω =
      (∑ i : Fin (d+1), shiftedSquare ((canonicalStart d x q).2 i)
        (brownianVariance t) (brownianRadial d noise t i ω)) / ((d:ℝ)+1) := by
  let p := canonicalStart d x q
  let y := (ouPath d noise p t ω).2
  have hy : Real.exp t • y = p.2 + Real.exp t • (noise t ω).2 :=
    canonical_radial_path_scaled d noise x q t ω
  have hex2 : Real.exp (2*t) = Real.exp t ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hnorm : Real.exp (2*t)*‖y‖^2 =
      ∑ i : Fin (d+1), (p.2 i + brownianRadial d noise t i ω)^2 := by
    calc
      _ = ‖Real.exp t • y‖^2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, hex2]
        ring
      _ = _ := by
        rw [hy, EuclideanSpace.real_norm_sq_eq]
        simp [brownianRadial]
  have hp : ∑ i : Fin (d+1), p.2 i ^ 2 = ((d:ℝ)+1)*q :=
    canonical_start_norm_sq d x q hq
  have hprod : Real.exp (2*t)*Real.exp (-2*t) = 1 := by
    rw [← Real.exp_add, show 2*t+(-2)*t=0 by ring, Real.exp_zero]
  unfold hdMartQ canonicalQ hdQlimit scaledQ
  change Real.exp (2*t)*(‖y‖^2 / ((d:ℝ)+1) - (1+(q-1)*Real.exp (-2*t))) = _
  unfold shiftedSquare brownianVariance
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← hnorm, hp]
  field_simp
  simp only [show (-2:ℝ)*t = -(2*t) by ring] at hprod ⊢
  linear_combination -(q-1)*((d:ℝ)+1)*hprod

variable [MeasurableSpace Ω]

/-- Classical facts about the OU driving noise. The first three fields are
one-coordinate Gaussian integration and independence at each fixed time.
The last three are measurability of first exit and the ordinary continuous-time
L² maximal inequality applied to the two centered exponential martingales.
These are supplied by the Brownian time change, its independent increments,
and the standard Doob inequality; no joint concentration or exit estimate is
assumed. -/
structure HDDrivingFacts (d : ℕ) (μ : Measure Ω) (noise : ℝ → Ω → HDPoint d) : Prop where
  axial : ∀ t : ℝ, 0 ≤ t → CenteredGaussianMoments μ (brownianAxial d noise t) (brownianVariance t)
  radial : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin (d+1),
    CenteredGaussianMoments μ (brownianRadial d noise t i) (brownianVariance t)
  independent : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin (d+1), i ≠ j →
    IndepFun (brownianRadial d noise t i) (brownianRadial d noise t j) μ
  exitMeas : ∀ D : Set (HDPoint d), IsOpen D → ∀ p : HDPoint d,
    Measurable (euclideanExit D (ouPath d noise p))
  doobMS : ∀ x q T δ : ℝ, 0 ≤ q → 0 ≤ T → 0 < δ →
    μ.real {ω | ∃ t ∈ Icc 0 T, δ ≤ |hdMartX x (canonicalX d noise x q) t ω|} ≤
      4*(∫ ω, hdMartX x (canonicalX d noise x q) T ω ^ 2 ∂μ)/δ^2
  doobMZ : ∀ x q T δ : ℝ, 0 ≤ q → 0 ≤ T → 0 < δ →
    μ.real {ω | ∃ t ∈ Icc 0 T, δ ≤ |hdMartQ q (canonicalQ d noise x q) t ω|} ≤
      4*(∫ ω, hdMartQ q (canonicalQ d noise x q) T ω ^ 2 ∂μ)/δ^2

/-- Construct the process interface, deriving the exact terminal second moments
from ordinary independent Gaussian coordinates. -/
def canonicalProcess (d : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : ℝ → Ω → HDPoint d) (H : HDDrivingFacts d μ noise)
    (x q : ℝ) (hq : 0 ≤ q) : HDProcess d μ x q where
  X := canonicalX d noise x q
  Q := canonicalQ d noise x q
  intMS := by
    intro T hT
    simp_rw [canonical_martX_eq]
    exact gaussian_axial_scaled_integrable (H.axial T hT) d
  intMZ := by
    intro T hT
    simp_rw [canonical_martQ_eq d noise x q T _ hq]
    exact gaussian_radial_scaled_integrable d _ _ _
      (H.radial T hT) (H.independent T hT)
  momentMS := by
    intro T hT
    simp_rw [canonical_martX_eq]
    exact gaussian_axial_scaled_second (H.axial T hT) d
  momentMZ := by
    intro T hT
    simp_rw [canonical_martQ_eq d noise x q T _ hq]
    exact gaussian_radial_scaled_second d _ _ _ q (H.radial T hT)
      (H.independent T hT) (canonical_start_norm_sq d x q hq)
  doobMS := fun T δ hT hδ => H.doobMS x q T δ hq hT hδ
  doobMZ := fun T δ hT hδ => H.doobMZ x q T δ hq hT hδ

/-- Euclidean survival for an arbitrary open domain, with the same OU path law. -/
def euclideanSurvival (d : ℕ) (μ : Measure Ω) (noise : ℝ → Ω → HDPoint d)
    (D : Set (HDPoint d)) (p : HDPoint d) (T : ℝ) : ℝ≥0∞ :=
  μ {ω | ENNReal.ofReal T < euclideanExit D (ouPath d noise p) ω}

/-- The ordinary deterministic-time killed Markov property, before choosing
any domain. The premise is a one-step conditioning identity in inequality form. -/
def HDKilledMarkov (d : ℕ) (μ : Measure Ω) (noise : ℝ → Ω → HDPoint d) : Prop :=
  ∀ D : Set (HDPoint d), IsOpen D → ∀ p : HDPoint d, p ∈ D →
    ∀ T S : ℝ, 0 ≤ T → 0 ≤ S → ∀ a : ℝ≥0∞,
    (∀ p' ∈ D, euclideanSurvival d μ noise D p' S ≤ a) →
    euclideanSurvival d μ noise D p (T+S) ≤ a*euclideanSurvival d μ noise D p T

/-- Isotropy of the OU law in the transverse coordinates: on any open domain
whose membership depends only on the axial coordinate and transverse norm,
rotating the initial transverse vector preserves the survival law. -/
def HDTransverseRotationInvariant (d : ℕ) (μ : Measure Ω)
    (noise : ℝ → Ω → HDPoint d) : Prop :=
  ∀ D : Set (HDPoint d), IsOpen D →
    (∀ p p' : HDPoint d, p.1 = p'.1 → ‖p.2‖ = ‖p'.2‖ → (p ∈ D ↔ p' ∈ D)) →
    ∀ p p' : HDPoint d, p.1 = p'.1 → ‖p.2‖ = ‖p'.2‖ → ∀ T : ℝ,
      euclideanSurvival d μ noise D p T = euclideanSurvival d μ noise D p' T

theorem canonicalStart_axial (d : ℕ) (p : HDPoint d) :
    (canonicalStart d (scaledX d p) (scaledQ d p)).1 = p.1 := by
  unfold canonicalStart hdPoint scaledX
  field_simp [hdScale_pos d |>.ne']

theorem canonicalStart_radial_norm (d : ℕ) (p : HDPoint d) :
    ‖(canonicalStart d (scaledX d p) (scaledQ d p)).2‖ = ‖p.2‖ := by
  unfold canonicalStart
  rw [hdPoint_norm d _ _ (Real.sqrt_nonneg _)]
  have hs : 0 < hdScale d := hdScale_pos d
  have hq : 0 ≤ scaledQ d p := by unfold scaledQ; positivity
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg p.2)).mp
  rw [mul_pow, hdScale_sq, Real.sq_sqrt hq]
  unfold scaledQ
  field_simp


end OrnsteinUhlenbeckTorsion
