module

public import problems.steinerberger_sphere_sequence.lean.Support.ShellAttainment
public import problems.steinerberger_sphere_sequence.lean.Support.AnnulusNonconvex

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric DistanceVariance.AnnulusMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Being an optimizer means minimizing the actual distance variance among
ALL unit-volume measurable finite-second-moment competitors. -/
def IsUnitDistanceMinimizer (S : Set E) : Prop :=
  MeasurableSet S ∧ volume S = 1 ∧ IntegrableOn (fun x : E => ‖x‖^2) S volume ∧
  ∀ T : Set E, MeasurableSet T → volume T = 1 →
    IntegrableOn (fun x : E => ‖x‖^2) T volume →
    uniformDistanceVariance S ≤ uniformDistanceVariance T

theorem global_optimizer_exists
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (coarse : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s →
      c * (∫ x in unitAnnulus (E := E) s, ‖x‖^2) ≤ uniformDistanceVariance (unitAnnulus (E := E) s)) :
    ∃ t : ℝ, 0 ≤ t ∧ IsUnitDistanceMinimizer (unitAnnulus (E:=E) t) := by
  obtain ⟨t,ht,hm⟩ := parameter_attainment coarse
  refine ⟨t,ht,(unitAnnulus_admissible t).1,unitAnnulus_mass t ht,(unitAnnulus_admissible t).2,?_⟩
  intro S hs hu hi
  obtain ⟨s,hp,hV⟩ := dominating_parameter S hs hu hi hK
  exact (hm s hp).trans hV

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma translate_mem (S : Set E) (x c : E) :
    x ∈ translateDomain S c ↔ x-c ∈ S := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro h
    exact ⟨x-c,h,sub_add_cancel _ _⟩

omit [Nontrivial E] in
private lemma translate_ae_congr (S T : Set E) (c : E) (h : S =ᵐ[(volume : Measure E)] T) :
    translateDomain S c =ᵐ[(volume : Measure E)] translateDomain T c := by
  have H := (measurePreserving_sub_right (volume : Measure E) c).quasiMeasurePreserving.ae h
  filter_upwards [H] with x hx
  exact (translate_mem S x c).trans (hx.trans (translate_mem T x c).symm)

/-- Weak spherical concavity and one competitor with a cavity suffice for annularity and nonconvexity of all minimizing sets. -/
theorem every_optimizer_a_genuine_annulus_of_weak
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (cavity : ∃ u : ℝ, 0 < u ∧ uniformDistanceVariance (unitAnnulus (E:=E) u) <
      uniformDistanceVariance (unitAnnulus (E:=E) 0))
    (S : Set E) (hS : IsUnitDistanceMinimizer S) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (centeredDomain S =ᵐ[(volume : Measure E)] radialBand a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ K =ᵐ[(volume : Measure E)] S := by
  obtain ⟨hm,hu,hi,hmin⟩ := hS
  obtain ⟨s,hs,hV,hcases⟩ := rigid_parameter_of_weak S hm hu hi hK
  have hall (u : ℝ) (hp : 0 ≤ u) : uniformDistanceVariance S ≤ uniformDistanceVariance (unitAnnulus (E:=E) u) :=
    hmin _ (unitAnnulus_admissible u).1 (unitAnnulus_mass u hp) (unitAnnulus_admissible u).2
  have heq := hcases.resolve_right (not_lt.mpr (hall s hs))
  have hspos : 0 < s := by
    refine lt_of_le_of_ne hs ?_
    rintro rfl
    obtain ⟨v,hv,hv'⟩ := cavity
    exact (not_lt.mpr ((hV.trans (hall v hv.le)))) hv'
  obtain ⟨a,b,ha,hab,hB,hole⟩ := unitAnnulus_geometry (E:=E) s hs
  rw [hB] at heq
  refine ⟨a,b,hole hspos,hab,heq,?_⟩
  intro K hKc hKS
  let c : E := -(∫ x in S, x)
  have hC : Convex ℝ (translateDomain K c) := by
    simpa only [translateDomain,add_comm c] using hKc.translate c
  have hKA : translateDomain K c =ᵐ[(volume : Measure E)] radialBand a b :=
    (translate_ae_congr K S c hKS).trans heq
  exact genuine_squared_band_not_convex_ae (volume : Measure E) (translateDomain K c) hC (hole hspos) hab hKA

/-- The nonconvexity of EVERY optimizer follows from spherical strict
concavity and the specific published cavity improvement over the ball.
These two inputs are **explicit hypotheses**, not hidden axioms.
Neither existence nor uniqueness of the positive minimizing radius is used. -/
theorem every_optimizer_a_genuine_annulus
    (hK : ∀ y : E, StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (cavity : ∃ u : ℝ, 0 < u ∧ uniformDistanceVariance (unitAnnulus (E:=E) u) <
      uniformDistanceVariance (unitAnnulus (E:=E) 0))
    (S : Set E) (hS : IsUnitDistanceMinimizer S) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (centeredDomain S =ᵐ[(volume : Measure E)] radialBand a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ K =ᵐ[(volume : Measure E)] S :=
  every_optimizer_a_genuine_annulus_of_weak (fun y => (hK y).concaveOn) cavity S hS

end DistanceVariance
#print axioms DistanceVariance.global_optimizer_exists
#print axioms DistanceVariance.every_optimizer_a_genuine_annulus

#print axioms DistanceVariance.every_optimizer_a_genuine_annulus_of_weak
