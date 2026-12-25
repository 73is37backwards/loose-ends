module

public import problems.steinerberger_sphere_sequence.lean.Support.Centering
public import problems.steinerberger_sphere_sequence.lean.Support.StrictMatchedVariance
public import problems.steinerberger_sphere_sequence.lean.Support.AnnulusMoments
public import problems.steinerberger_sphere_sequence.lean.Support.VolumeScaling

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma exists_unit_vector : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx⟩

/-- Global reduction over all competitors of unit Lebesgue volume. No centeredness
or matching-annulus assumption: the theorem supplies a single annulus of
the same centered second moment and no higher actual distance variance.
The only geometric premise is concavity of the *spherical* kernel (d≥3). -/
theorem exists_dominating_annulus (S : Set E) (hS : MeasurableSet S)
    (hu : volume S = 1) (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ volume (radialBand (E := E) a b) = 1 ∧
      (∫ x in radialBand (E := E) a b, ‖x‖^2) = (∫ x in centeredDomain S, ‖x‖^2) ∧
      uniformDistanceVariance (radialBand (E := E) a b) ≤ uniformDistanceVariance S := by
  obtain ⟨hm,hv,hi,hz,hvar⟩ := center_domain S hS hu h2
  obtain ⟨a,b,ha,hab,h1,heq⟩ :=
    DistanceVariance.AnnulusMoments.exists_matching_squared_band volume (centeredDomain S) hm hv hi
  obtain ⟨e,he⟩ := exists_unit_vector (E := E)
  exact ⟨a,b,ha,hab,h1,heq,(matched_band_variance (centeredDomain S) hm a b ha hab hv h1 hi hz
    heq.symm e he hK).trans_eq hvar⟩

/-- A distinct centered competitor loses strictly already under weak spherical concavity. -/
theorem exists_dominating_annulus_rigid_of_weak (S : Set E) (hS : MeasurableSet S)
    (hu : volume S = 1) (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ volume (radialBand (E := E) a b) = 1 ∧
      (∫ x in radialBand (E := E) a b, ‖x‖^2) = (∫ x in centeredDomain S, ‖x‖^2) ∧
      ((centeredDomain S =ᵐ[(volume : Measure E)] radialBand a b) ∨
       uniformDistanceVariance (radialBand (E := E) a b) < uniformDistanceVariance S) := by
  obtain ⟨hm,hv,hi,hz,hvar⟩ := center_domain S hS hu h2
  obtain ⟨a,b,ha,hab,h1,heq⟩ :=
    DistanceVariance.AnnulusMoments.exists_matching_squared_band volume (centeredDomain S) hm hv hi
  obtain ⟨e,he⟩ := exists_unit_vector (E := E)
  refine ⟨a,b,ha,hab,h1,heq,?_⟩
  by_cases hn : centeredDomain S =ᵐ[(volume : Measure E)] radialBand a b
  · exact Or.inl hn
  · exact Or.inr ((matched_band_variance_strict_of_weak (centeredDomain S) hm a b ha hab hv h1 hi hz
      heq.symm e he hK hn).trans_eq hvar)

/-- Under strict spherical concavity (d≥4), every centered body different
a.e. from its selected annulus loses strictly. -/
theorem exists_dominating_annulus_rigid (S : Set E) (hS : MeasurableSet S)
    (hu : volume S = 1) (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume)
    (hK : ∀ y : E, StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ volume (radialBand (E := E) a b) = 1 ∧
      (∫ x in radialBand (E := E) a b, ‖x‖^2) = (∫ x in centeredDomain S, ‖x‖^2) ∧
      ((centeredDomain S =ᵐ[(volume : Measure E)] radialBand a b) ∨
       uniformDistanceVariance (radialBand (E := E) a b) < uniformDistanceVariance S) :=
  exists_dominating_annulus_rigid_of_weak S hS hu h2 (fun y => (hK y).concaveOn)

/-- The same shape reduction at arbitrary positive finite volume. Unlike the
unit-volume convenience definition, normalizedDistanceVariance explicitly
uses the conditional (normalized restricted Lebesgue) probability laws. -/
theorem arbitrary_volume_dominating_annulus (S : Set E) (hS : MeasurableSet S)
    (hn : volume S ≠ 0) (hf : volume S ≠ ⊤)
    (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ volume (radialBand (E := E) a b) = volume S ∧
      normalizedDistanceVariance (radialBand (E := E) a b) ≤ normalizedDistanceVariance S := by
  obtain ⟨r,hr,h1,hscale⟩ := exists_unit_rescaling S hn hf
  let f : E → E := fun x => r • x
  have he : MeasurableEmbedding f :=
    (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv.measurableEmbedding
  have hs : MeasurableSet (r • S) := he.measurableSet_image' hS
  obtain ⟨a,b,ha,hab,hu,_,hvar⟩ := exists_dominating_annulus (r • S) hs h1
    (unit_rescaling_integrable hn h2 hr h1) hK
  let T := radialBand (E := E) a b
  have eqT := homothety_band (E := E) (inv_pos.mpr hr) a b
  refine ⟨(r⁻¹)^2*a,(r⁻¹)^2*b,mul_nonneg (sq_nonneg _) ha,
    mul_lt_mul_of_pos_left hab (sq_pos_of_pos (inv_pos.mpr hr)),?_,?_⟩
  · rw [← eqT]
    have hback : r⁻¹ • (r • S) = S := inv_smul_smul₀ hr.ne' S
    calc
      volume (r⁻¹ • T) = volume (r⁻¹ • (r • S)) := by
        rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le),
          Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le),h1]
        change _*volume (radialBand (E := E) a b)=_
        rw [hu]
      _ = volume S := congrArg volume hback
  · rw [← eqT,normalized_variance_scale r⁻¹ (inv_pos.mpr hr),normalized_eq_unit hu]
    rw [hscale] at hvar
    have H := mul_le_mul_of_nonneg_left hvar (sq_nonneg r⁻¹)
    convert H using 1
    field_simp [hr.ne']

end DistanceVariance
#print axioms DistanceVariance.exists_dominating_annulus
#print axioms DistanceVariance.exists_dominating_annulus_rigid
#print axioms DistanceVariance.arbitrary_volume_dominating_annulus

#print axioms DistanceVariance.exists_dominating_annulus_rigid_of_weak
