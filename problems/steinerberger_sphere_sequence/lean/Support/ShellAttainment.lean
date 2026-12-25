module

public import problems.steinerberger_sphere_sequence.lean.Support.ShellContinuity

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric DistanceVariance.AnnulusMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def unitWidth (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] : ℝ := (unitvol (volume : Measure E))⁻¹
def unitAnnulus (s : ℝ) : Set E := shell (unitWidth E) s

omit [Nontrivial E] in
private lemma width_pos : 0 < unitWidth E := inv_pos.mpr (unitvol_pos volume)
omit [Nontrivial E] in
private lemma width_eq : unitvol (volume : Measure E)*unitWidth E = 1 :=
  mul_inv_cancel₀ (unitvol_pos volume).ne'

theorem unitAnnulus_mass (s : ℝ) (hs : 0 ≤ s) : volume (unitAnnulus (E:=E) s) = 1 := by
  rw [unitAnnulus,shell_mass_eq volume _ _ width_pos hs,width_eq,ENNReal.ofReal_one]

theorem unitAnnulus_geometry (s : ℝ) (hs : 0 ≤ s) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ unitAnnulus (E:=E) s = radialBand a b ∧ (0 < s → 0 < a) := by
  let d := dimension E
  let R := radius d
  let w := unitWidth E
  have hd : 0 < d := Module.finrank_pos
  have hw : 0<w := width_pos
  have h1 : 0 ≤ R s := radius_nonneg _ hs
  have h2 : 0 ≤ R (s+w) := radius_nonneg _ (by linarith)
  have hlt : R s < R (s+w) := radius_strictMono _ hd hs (by change 0 ≤ s+w; linarith) (by linarith)
  refine ⟨(R s)^2,(R (s+w))^2,sq_nonneg _,(sq_lt_sq₀ h1 h2).mpr hlt,band_eq_sq _ _ h1 h2,?_⟩
  intro h; exact sq_pos_of_pos (Real.rpow_pos_of_pos h _)

omit [Nontrivial E] in
theorem unitAnnulus_admissible (s : ℝ) : MeasurableSet (unitAnnulus (E:=E) s) ∧
    IntegrableOn (fun x : E => ‖x‖^2) (unitAnnulus s) volume :=
  ⟨(band_closed _ _).measurableSet,band_integrable _ _ _ _⟩

private lemma parameter_match (S : Set E) (hm : MeasurableSet S) (hv : volume S = 1)
    (hi : IntegrableOn (fun x : E => ‖x‖^2) S volume) :
    ∃ s : ℝ, 0 ≤ s ∧ (∫ x in unitAnnulus (E:=E) s, ‖x‖^2) = ∫ x in S, ‖x‖^2 := by
  obtain ⟨s,hs,_⟩ := exists_unique_matching_shell volume S hm (by simp [hv]) (by simp [hv]) hi
  refine ⟨s,hs.1,?_⟩
  simpa only [unitAnnulus,unitWidth,measureReal_def,hv,ENNReal.toReal_one,one_div] using hs.2.2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma unit_vec : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx⟩

theorem dominating_parameter (S : Set E) (hS : MeasurableSet S)
    (hu : volume S = 1) (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ s : ℝ, 0 ≤ s ∧ uniformDistanceVariance (unitAnnulus (E := E) s) ≤ uniformDistanceVariance S := by
  obtain ⟨hm,hv,hi,hz,hvar⟩ := center_domain S hS hu h2
  obtain ⟨s,hs,hmom⟩ := parameter_match (centeredDomain S) hm hv hi
  obtain ⟨a,b,ha,hab,heq,_⟩ := unitAnnulus_geometry (E:=E) s hs
  obtain ⟨e,he⟩ := unit_vec (E:=E)
  have h1 := unitAnnulus_mass (E:=E) s hs
  rw [heq] at h1 hmom
  exact ⟨s,hs,heq ▸ (matched_band_variance (centeredDomain S) hm a b ha hab hv h1 hi hz
    hmom.symm e he hK).trans_eq hvar⟩

/-- Rigidity of the shape parameter using strong negative type rather than strictly concave kernels. -/
theorem rigid_parameter_of_weak (S : Set E) (hS : MeasurableSet S)
    (hu : volume S = 1) (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ s : ℝ, 0 ≤ s ∧ uniformDistanceVariance (unitAnnulus (E := E) s) ≤ uniformDistanceVariance S ∧
      (centeredDomain S =ᵐ[(volume : Measure E)] unitAnnulus s ∨
        uniformDistanceVariance (unitAnnulus (E := E) s) < uniformDistanceVariance S) := by
  obtain ⟨hm,hv,hi,hz,hvar⟩ := center_domain S hS hu h2
  obtain ⟨s,hs,hmom⟩ := parameter_match (centeredDomain S) hm hv hi
  obtain ⟨a,b,ha,hab,heq,_⟩ := unitAnnulus_geometry (E:=E) s hs
  obtain ⟨e,he⟩ := unit_vec (E:=E)
  have h1 := unitAnnulus_mass (E:=E) s hs
  rw [heq] at h1 hmom
  refine ⟨s,hs,?_,?_⟩ <;> rw [heq]
  · exact (matched_band_variance (centeredDomain S) hm a b ha hab hv h1 hi hz hmom.symm e he
      hK).trans_eq hvar
  · by_cases hn : centeredDomain S =ᵐ[(volume : Measure E)] radialBand a b
    · exact Or.inl hn
    · exact Or.inr ((matched_band_variance_strict_of_weak (centeredDomain S) hm a b ha hab hv h1 hi hz
        hmom.symm e he hK hn).trans_eq hvar)

theorem rigid_parameter (S : Set E) (hS : MeasurableSet S)
    (hu : volume S = 1) (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume)
    (hK : ∀ y : E, StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ s : ℝ, 0 ≤ s ∧ uniformDistanceVariance (unitAnnulus (E := E) s) ≤ uniformDistanceVariance S ∧
      (centeredDomain S =ᵐ[(volume : Measure E)] unitAnnulus s ∨
        uniformDistanceVariance (unitAnnulus (E := E) s) < uniformDistanceVariance S) :=
  rigid_parameter_of_weak S hS hu h2 (fun y => (hK y).concaveOn)

/-- The one-dimensional profile attains its minimum, conditional on a uniform
positive variance/second-moment lower bound for these concrete annuli. -/
theorem parameter_attainment
    (coarse : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s →
      c * (∫ x in unitAnnulus (E := E) s, ‖x‖^2) ≤ uniformDistanceVariance (unitAnnulus (E := E) s)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ s : ℝ, 0 ≤ s →
      uniformDistanceVariance (unitAnnulus (E := E) t) ≤ uniformDistanceVariance (unitAnnulus (E := E) s) := by
  obtain ⟨c,hc,h⟩ := coarse
  let V := fun t => uniformDistanceVariance (unitAnnulus (E := E) t)
  let w := unitWidth E
  have H := momentProfile_unbounded (volume : Measure E) w width_pos (V 0 / c)
  obtain ⟨b,hb,hbV⟩ := H
  have hcont : ContinuousOn V (Ici 0) := shell_variance_continuousOn w width_pos width_eq
  obtain ⟨t,ht,htm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb)
    (hcont.mono (show Icc 0 b ⊆ Ici 0 from Icc_subset_Ici_self))
  refine ⟨t,ht.1,?_⟩
  intro s hs
  by_cases hs' : s ≤ b
  · exact htm ⟨hs,hs'⟩
  · have hb' : (0:ℝ) ≤ b := hb
    have Hs := (momentProfile_strictMono (volume : Measure E) w width_pos) hb hs (lt_of_not_ge hs')
    have Hs' : V 0 < c*momentProfile (volume : Measure E) w s := by
      have hh := (div_lt_iff₀ hc).mp (hbV.trans Hs)
      linarith only [hh]
    have yh := h s hs
    change c*(∫ x in shell w s, ‖x‖^2 ∂(volume : Measure E)) ≤ V s at yh
    rw [shell_second volume w s width_pos hs] at yh
    exact (htm (show (0:ℝ) ∈ Icc 0 b from ⟨le_rfl,hb'⟩)).trans (Hs'.le.trans yh)

end DistanceVariance
#print axioms DistanceVariance.parameter_attainment
#print axioms DistanceVariance.rigid_parameter

#print axioms DistanceVariance.rigid_parameter_of_weak
