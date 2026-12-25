module

public import problems.steinerberger_distance_variance.lean.GlobalShape

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Module DistanceVariance.AnnulusMoments
open scoped Pointwise symmDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def IsPrescribedVolumeMinimizer (S : Set E) : Prop :=
  MeasurableSet S ∧ volume S ≠ 0 ∧ volume S ≠ ⊤ ∧ IntegrableOn (fun x : E => ‖x‖^2) S volume ∧
  ∀ T : Set E, MeasurableSet T → volume T = volume S →
    IntegrableOn (fun x : E => ‖x‖^2) T volume →
    normalizedDistanceVariance S ≤ normalizedDistanceVariance T

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem scaled_meas (r : ℝ) (hr : 0 < r) {S : Set E} (hs : MeasurableSet S) :
    MeasurableSet (r • S) := hs.const_smul_of_ne_zero hr.ne'

omit [Nontrivial E] in
theorem scaled_mass_eq {r : ℝ} (hr : 0<r) {S T : Set E} (h : volume S = volume T) :
    volume (r • S) = volume (r • T) := by
  rw [Measure.addHaar_smul_of_nonneg volume hr.le,Measure.addHaar_smul_of_nonneg volume hr.le,h]

omit [Nontrivial E] in
theorem scaled_integrable_on (r : ℝ) (hr : 0 < r) {S : Set E}
    (hn : volume S ≠ 0) (hf : volume S ≠ ⊤)
    (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume) :
    IntegrableOn (fun x : E => ‖x‖^2) (r • S) volume := by
  have hp := homothety_uniform r hr S
  have h : Integrable (fun x : E => ‖x‖^2) (ProbabilityTheory.cond volume S) :=
    h2.smul_measure (ENNReal.inv_ne_top.mpr hn)
  have hc : Integrable (fun x : E => ‖r • x‖^2) (ProbabilityTheory.cond volume S) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow] using h.const_mul (r^2)
  have hh := (hp.integrable_comp (g := fun x : E => ‖x‖^2) (by fun_prop)).mp hc
  have hn' : volume (r • S) ≠ 0 := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' hn
  have hf' : volume (r • S) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hf') (ENNReal.inv_ne_top.mpr hn')).mp hh

omit [Nontrivial E] in
theorem isMinimizer_homothety (r : ℝ) (hr : 0<r) {S : Set E}
    (hmin : IsPrescribedVolumeMinimizer S) : IsPrescribedVolumeMinimizer (r • S) := by
  obtain ⟨hs,hn,hf,h2,hmin⟩ := hmin
  have hv : volume (r • S) = ENNReal.ofReal (r^finrank ℝ E)*volume S :=
    Measure.addHaar_smul_of_nonneg volume hr.le S
  have hn' : volume (r • S) ≠ 0 := hv ▸ mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' hn
  have hf' : volume (r • S) ≠ ⊤ := hv ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  refine ⟨scaled_meas r hr hs,hn',hf',scaled_integrable_on r hr hn hf h2,?_⟩
  intro T hT hmass h2T
  have Hm : volume (r⁻¹ • T) = volume S := by
    simpa only [inv_smul_smul₀ hr.ne'] using scaled_mass_eq (inv_pos.mpr hr) hmass
  have Hp := hmin (r⁻¹ • T) (scaled_meas _ (inv_pos.mpr hr) hT) Hm
    (scaled_integrable_on _ (inv_pos.mpr hr) (hmass ▸ hn') (hmass ▸ hf') h2T)
  rw [normalized_variance_scale _ (inv_pos.mpr hr)] at Hp
  rw [normalized_variance_scale r hr]
  have H := mul_le_mul_of_nonneg_left Hp (sq_nonneg r)
  calc
    _ ≤ r^2*(r⁻¹^2*normalizedDistanceVariance T) := H
    _ = _ := by field_simp [hr.ne']

omit [Nontrivial E] in
lemma equivalent_unit {S : Set E} (hs : volume S = 1) :
    IsPrescribedVolumeMinimizer S ↔ IsUnitDistanceMinimizer S := by
  constructor
  · rintro ⟨hm,_,_,h2,h⟩
    refine ⟨hm,hs,h2,?_⟩; intro T ht hv hi
    simpa only [normalized_eq_unit hs,normalized_eq_unit hv] using h T ht (hv.trans hs.symm) hi
  · rintro ⟨hm,_,h2,h⟩
    refine ⟨hm,by simp [hs],by simp [hs],h2,?_⟩; intro T ht hv hi
    have hu := hv.trans hs
    simpa only [normalized_eq_unit hs,normalized_eq_unit hu] using h T ht hu hi

/-- At every prescribed finite positive volume there exists an optimizer.
Only the indicated spherical concavity and concrete coercivity inputs remain. -/
theorem arbitrary_volume_optimizer_exists (Sref : Set E)
    (hn : volume Sref ≠ 0) (hf : volume Sref ≠ ⊤)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (coarse : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s →
      c * (∫ x in unitAnnulus (E := E) s, ‖x‖^2) ≤ uniformDistanceVariance (unitAnnulus (E := E) s)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ volume (radialBand (E:=E) a b) = volume Sref ∧
      IsPrescribedVolumeMinimizer (radialBand (E:=E) a b) := by
  obtain ⟨r,hr,h1,_⟩ := exists_unit_rescaling Sref hn hf
  obtain ⟨s,hs,hopt⟩ := global_optimizer_exists hK coarse
  obtain ⟨a,b,ha,hab,hB,_⟩ := unitAnnulus_geometry (E := E) s hs
  have mu := unitAnnulus_mass (E := E) s hs
  rw [hB] at mu hopt
  have H := isMinimizer_homothety _ (inv_pos.mpr hr) ((equivalent_unit mu).mpr hopt)
  have hm := scaled_mass_eq (inv_pos.mpr hr) (mu.trans h1.symm)
  simp only [inv_smul_smul₀ hr.ne',homothety_band (inv_pos.mpr hr)] at H hm
  exact ⟨_,_,mul_nonneg (sq_nonneg _) ha,mul_lt_mul_of_pos_left hab (sq_pos_of_pos (inv_pos.mpr hr)),hm,H⟩

omit [Nontrivial E] in
lemma scaled_ae {S T : Set E} (r : ℝ) (hr : 0 < r)
    (h : S =ᵐ[(volume : Measure E)] T) : r • S =ᵐ[(volume : Measure E)] r • T := by
  rw [← measure_symmDiff_eq_zero_iff] at h ⊢
  rw [← smul_set_symmDiff₀ hr.ne',Measure.addHaar_smul_of_nonneg volume hr.le,h,mul_zero]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma scaled_translate (r : ℝ) (S : Set E) (c : E) :
    r • translateDomain S c = translateDomain (r • S) (r • c) := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨r • y,⟨y,hy,rfl⟩,(smul_add r y c).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y+c,⟨y,hy,rfl⟩,smul_add r y c⟩

/-- Classification at every positive finite volume under weak spherical concavity and the cavity inequality. -/
theorem arbitrary_volume_every_optimizer_annulus_of_weak
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (cavity : ∃ u : ℝ, 0 < u ∧ uniformDistanceVariance (unitAnnulus (E:=E) u) <
      uniformDistanceVariance (unitAnnulus (E:=E) 0))
    (S : Set E) (hm : IsPrescribedVolumeMinimizer S) :
    ∃ c : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (translateDomain S c =ᵐ[(volume : Measure E)] radialBand a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ K =ᵐ[(volume : Measure E)] S := by
  obtain ⟨r,hr,h1,_⟩ := exists_unit_rescaling S hm.2.1 hm.2.2.1
  obtain ⟨a,b,ha,hab,hA,hNC⟩ := every_optimizer_a_genuine_annulus_of_weak hK cavity
    (r • S) ((equivalent_unit h1).mp (isMinimizer_homothety r hr hm))
  set c : E := -(∫ x in r • S, x)
  change translateDomain (r • S) c =ᵐ[(volume : Measure E)] radialBand a b at hA
  have H := scaled_ae r⁻¹ (inv_pos.mpr hr) hA
  rw [scaled_translate,inv_smul_smul₀ hr.ne',homothety_band (inv_pos.mpr hr)] at H
  refine ⟨r⁻¹ • c,_,_,mul_pos (sq_pos_of_pos (inv_pos.mpr hr)) ha,
    mul_lt_mul_of_pos_left hab (sq_pos_of_pos (inv_pos.mpr hr)),H,?_⟩
  intro K hKc heq
  exact hNC (r • K) (hKc.smul r) (scaled_ae r hr heq)

/-- Each optimizer at any positive finite volume is a translated genuine
annulus up to Lebesgue null sets, and no convex representative exists. -/
theorem arbitrary_volume_every_optimizer_annulus
    (hK : ∀ y : E, StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (cavity : ∃ u : ℝ, 0 < u ∧ uniformDistanceVariance (unitAnnulus (E:=E) u) <
      uniformDistanceVariance (unitAnnulus (E:=E) 0))
    (S : Set E) (hm : IsPrescribedVolumeMinimizer S) :
    ∃ c : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (translateDomain S c =ᵐ[(volume : Measure E)] radialBand a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ K =ᵐ[(volume : Measure E)] S :=
  arbitrary_volume_every_optimizer_annulus_of_weak (fun y => (hK y).concaveOn) cavity S hm

end DistanceVariance
#print axioms DistanceVariance.arbitrary_volume_optimizer_exists
#print axioms DistanceVariance.arbitrary_volume_every_optimizer_annulus

#print axioms DistanceVariance.arbitrary_volume_every_optimizer_annulus_of_weak
