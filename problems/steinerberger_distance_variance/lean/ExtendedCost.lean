module

public import problems.steinerberger_distance_variance.lean.GeneralVolume

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Module DistanceVariance.AnnulusMoments
open scoped Pointwise ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
theorem pair_distance_L2_iff (ρ : Measure E) [IsProbabilityMeasure ρ] :
    MemLp (fun z : E × E => dist z.1 z.2) 2 (ρ.prod ρ) ↔
      Integrable (fun x : E => ‖x‖^2) ρ := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.integrable_sq.prod_right_ae.exists
    have H : MemLp (fun y : E => y-x) 2 ρ := by
      apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      simpa only [dist_eq_norm,norm_sub_rev x] using hx
    have hi : MemLp (fun y : E => y) 2 ρ := by
      have HH : MemLp (fun y : E => (y-x)+x) 2 ρ := H.add (memLp_const (μ := ρ) x)
      simpa only [sub_add_cancel] using HH
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp hi
  · intro h
    have hi : MemLp (fun x : E => x) 2 ρ := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr h
    simpa only [Pi.sub_apply,dist_eq_norm] using ((hi.comp_fst ρ).sub (hi.comp_snd ρ)).norm

/-- This ENNReal-valued variance does not turn an infinite variance into zero. -/
def extendedNormalizedVariance (S : Set E) : ℝ≥0∞ :=
  evariance (fun z : E × E => dist z.1 z.2)
    ((ProbabilityTheory.cond volume S).prod (ProbabilityTheory.cond volume S))

omit [Nontrivial E] in
theorem finite_extended_iff {S : Set E} (hn : volume S ≠ 0) (hf : volume S ≠ ⊤) :
    extendedNormalizedVariance S < ⊤ ↔ IntegrableOn (fun x : E => ‖x‖^2) S volume := by
  let ρ := ProbabilityTheory.cond (volume : Measure E) S
  have : IsProbabilityMeasure ρ := cond_isProbabilityMeasure_of_finite hn hf
  change evariance (fun z : E × E => dist z.1 z.2) (ρ.prod ρ) < ⊤ ↔ _
  rw [evariance_lt_top_iff_memLp (by fun_prop),pair_distance_L2_iff]
  exact integrable_smul_measure (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hn)

omit [Nontrivial E] in
theorem extended_eq_ofReal {S : Set E} (hn : volume S ≠ 0) (hf : volume S ≠ ⊤)
    (hi : IntegrableOn (fun x : E => ‖x‖^2) S volume) :
    extendedNormalizedVariance S = ENNReal.ofReal (normalizedDistanceVariance S) := by
  exact (ENNReal.ofReal_toReal ((finite_extended_iff hn hf).mpr hi).ne).symm

/-- Minimization among *all* measurable positive-finite-volume sets sharing the
given volume, with no second-moment restriction on the competitors. -/
def IsExtendedMinimizer (S : Set E) : Prop :=
  MeasurableSet S ∧ volume S ≠ 0 ∧ volume S ≠ ⊤ ∧
  ∀ T : Set E, MeasurableSet T → volume T = volume S → extendedNormalizedVariance S ≤ extendedNormalizedVariance T

theorem extended_minimizer_iff (S : Set E) : IsExtendedMinimizer S ↔ IsPrescribedVolumeMinimizer S := by
  constructor
  · rintro ⟨hm,hn,hf,hall⟩
    obtain ⟨r,hr,h1,_⟩ := exists_unit_rescaling S hn hf
    let B := unitAnnulus (E:=E) 0
    have hB : volume B = 1 := unitAnnulus_mass 0 le_rfl
    have hmB : volume (r⁻¹ • B) = volume S := by
      simpa only [inv_smul_smul₀ hr.ne'] using scaled_mass_eq (inv_pos.mpr hr) (hB.trans h1.symm)
    have h2B := scaled_integrable_on _ (inv_pos.mpr hr) (by simp [hB] : volume B ≠ 0) (by simp [hB])
      (unitAnnulus_admissible (E:=E) 0).2
    have hfin := (finite_extended_iff (hmB ▸ hn) (hmB ▸ hf)).mpr h2B
    have hle := hall (r⁻¹ • B) (scaled_meas _ (inv_pos.mpr hr) (unitAnnulus_admissible 0).1) hmB
    have hs := (finite_extended_iff hn hf).mp (hle.trans_lt hfin)
    refine ⟨hm,hn,hf,hs,?_⟩
    intro T ht hv hi
    have h := hall T ht hv
    rw [extended_eq_ofReal hn hf hs,extended_eq_ofReal (hv ▸ hn) (hv ▸ hf) hi] at h
    exact (ENNReal.ofReal_le_ofReal_iff (variance_nonneg _ _)).mp h
  · rintro ⟨hm,hn,hf,hs,hall⟩
    refine ⟨hm,hn,hf,?_⟩
    intro T ht hv
    by_cases hi : IntegrableOn (fun x : E => ‖x‖^2) T volume
    · rw [extended_eq_ofReal hn hf hs,extended_eq_ofReal (hv ▸ hn) (hv ▸ hf) hi]
      exact ENNReal.ofReal_le_ofReal (hall T ht hv hi)
    · have htop : extendedNormalizedVariance T = ⊤ := by
        by_contra ht'
        exact hi ((finite_extended_iff (hv ▸ hn) (hv ▸ hf)).mp (lt_top_iff_ne_top.mpr ht'))
      simp [htop]

/-- Extended-variance existence plus exact shape using only weak spherical concavity, coercivity and the cavity inequality. -/
theorem geometric_variance_classification_of_weak (v : ℝ) (hv : 0 < v)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (coarse : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s →
      c * (∫ x in unitAnnulus (E := E) s, ‖x‖^2) ≤ uniformDistanceVariance (unitAnnulus (E := E) s))
    (cavity : ∃ u : ℝ, 0 < u ∧ uniformDistanceVariance (unitAnnulus (E:=E) u) <
      uniformDistanceVariance (unitAnnulus (E:=E) 0)) :
    (∃ S : Set E, volume S = ENNReal.ofReal v ∧ IsExtendedMinimizer S) ∧
    ∀ S : Set E, IsExtendedMinimizer S → ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (translateDomain S z =ᵐ[(volume : Measure E)] radialBand a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ K =ᵐ[(volume : Measure E)] S := by
  constructor
  · let β := unitvol (volume : Measure E)
    let w := v/β
    have hβ : 0 < β := unitvol_pos volume
    have hw : 0 < w := div_pos hv hβ
    let B := shell (E:=E) w 0
    have hB : volume B = ENNReal.ofReal v := by
      change volume (shell w 0) = ENNReal.ofReal v
      rw [shell_mass_eq volume w 0 hw le_rfl]
      congr 1; change β*(v/β) = v; field_simp [hβ.ne']
    obtain ⟨a,b,_,_,hm,ho⟩ := arbitrary_volume_optimizer_exists B
      (hB ▸ (ENNReal.ofReal_pos.mpr hv).ne') (hB ▸ ENNReal.ofReal_ne_top)
      hK coarse
    exact ⟨radialBand a b,hm.trans hB,(extended_minimizer_iff _).mpr ho⟩
  · intro S h
    exact arbitrary_volume_every_optimizer_annulus_of_weak hK cavity S ((extended_minimizer_iff S).mp h)

/-- Conditional global shape theorem, including infinite-second-moment
competitors via the ENNReal variance. The units are ordinary Lebesgue volume;
v is any positive real number, not a reference set. The three inputs are
explicit; no source-specific proposition has been declared as an axiom. -/
theorem geometric_variance_classification (v : ℝ) (hv : 0 < v)
    (hK : ∀ y : E, StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (coarse : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s →
      c * (∫ x in unitAnnulus (E := E) s, ‖x‖^2) ≤ uniformDistanceVariance (unitAnnulus (E := E) s))
    (cavity : ∃ u : ℝ, 0 < u ∧ uniformDistanceVariance (unitAnnulus (E:=E) u) <
      uniformDistanceVariance (unitAnnulus (E:=E) 0)) :
    (∃ S : Set E, volume S = ENNReal.ofReal v ∧ IsExtendedMinimizer S) ∧
    ∀ S : Set E, IsExtendedMinimizer S → ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (translateDomain S z =ᵐ[(volume : Measure E)] radialBand a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ K =ᵐ[(volume : Measure E)] S :=
  geometric_variance_classification_of_weak v hv (fun y => (hK y).concaveOn) coarse cavity

end DistanceVariance
#print axioms DistanceVariance.pair_distance_L2_iff
#print axioms DistanceVariance.extended_minimizer_iff

#print axioms DistanceVariance.geometric_variance_classification

#print axioms DistanceVariance.geometric_variance_classification_of_weak
