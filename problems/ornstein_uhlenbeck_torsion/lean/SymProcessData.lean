module
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimProcessData
public import problems.ornstein_uhlenbeck_torsion.lean.SymTransfer
public import problems.ornstein_uhlenbeck_torsion.lean.SymExitBounds

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*}

variable [MeasurableSpace Ω]

def canonicalSymSurvival (d : ℕ) (μ : Measure Ω) (noise : ℝ → Ω → HDPoint d)
    (x q T : ℝ) : ℝ≥0∞ :=
  μ {ω | ENNReal.ofReal T < symExitTime (canonicalX d noise x q) (canonicalQ d noise x q) ω}

theorem canonicalSymSurvival_eq_euclidean (d : ℕ) (μ : Measure Ω)
    (noise : ℝ → Ω → HDPoint d) (x q T : ℝ) :
    canonicalSymSurvival d μ noise x q T =
      euclideanSurvival d μ noise (symDomain d) (canonicalStart d x q) T := by
  unfold canonicalSymSurvival euclideanSurvival canonicalX canonicalQ
  simp_rw [← sym_euclidean_exit_eq]

/-- The ordinary killed Markov property specializes to the centrally symmetric
cone family, using only transverse rotational invariance and canonical starts. -/
theorem symMarkovRestart_of_classical (d : ℕ) (μ : Measure Ω)
    (noise : ℝ → Ω → HDPoint d) (M : HDKilledMarkov d μ noise)
    (R : HDTransverseRotationInvariant d μ noise) :
    ∀ x q T S : ℝ, ∀ a : ℝ≥0∞, 0 ≤ q → symInside x q → 0 ≤ T → 0 ≤ S →
      (∀ x' q' : ℝ, 0 ≤ q' → symInside x' q' → canonicalSymSurvival d μ noise x' q' S ≤ a) →
      canonicalSymSurvival d μ noise x q (T+S) ≤ a*canonicalSymSurvival d μ noise x q T := by
  intro x q T S a hq hi ht hs hsurv
  have hp := symPoint_inside_scaled d hq hi
  have hbound : ∀ p ∈ symDomain d, euclideanSurvival d μ noise (symDomain d) p S ≤ a := by
    intro p hp'
    have hq' : 0 ≤ scaledQ d p := by unfold scaledQ; positivity
    have hin : symInside (scaledX d p) (scaledQ d p) := (symDomain_scaledXQ d p).mp hp'
    have H := hsurv _ _ hq' hin
    rw [canonicalSymSurvival_eq_euclidean] at H
    have heq := R (symDomain d) (symDomain_open d) (symDomain_rotational d)
      (canonicalStart d (scaledX d p) (scaledQ d p)) p
      (canonicalStart_axial d p) (canonicalStart_radial_norm d p) S
    exact heq ▸ H
  simp_rw [canonicalSymSurvival_eq_euclidean]
  exact M (symDomain d) (symDomain_open d) (canonicalStart d x q) hp T S ht hs a hbound

/-- Assemble the symmetric-domain exit process from the same Gaussian and
martingale data, the generic exit measurability and the ordinary Markov law. -/
def canonicalSymFamily (d : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : ℝ → Ω → HDPoint d) (H : HDDrivingFacts d μ noise)
    (M : HDKilledMarkov d μ noise) (R : HDTransverseRotationInvariant d μ noise) :
    SymProcessFamily d μ where
  process := fun x q hq => canonicalProcess d μ noise H x q hq
  exitMeas := by
    intro x q hq
    have E := H.exitMeas (symDomain d) (symDomain_open d) (canonicalStart d x q)
    have he : euclideanExit (symDomain d) (ouPath d noise (canonicalStart d x q)) =
        symExitTime (canonicalX d noise x q) (canonicalQ d noise x q) :=
      funext (sym_euclidean_exit_eq (ouPath d noise (canonicalStart d x q)))
    rw [he] at E
    exact E
  markovTail := by
    intro x q T S a hq hi ht hs hsurv
    exact symMarkovRestart_of_classical d μ noise M R x q T S a hq hi ht hs
      (fun x' q' hq' hi' => hsurv x' q' hq' hi')

end OrnsteinUhlenbeckTorsion
