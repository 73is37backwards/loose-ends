module

public import problems.steinerberger_distance_variance.lean.LebesgueCompletion
public import problems.steinerberger_distance_variance.lean.DimensionKernel

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric DistanceVariance.AnnulusMoments
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem annular_rigidity_of_concavity (S:Set E) (hS:IsLebesgueMinimizer S)
    (hK:∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ z:E, ∃ a b:ℝ, 0≤a ∧ a<b ∧ translateDomain S z =ᵐ[volume] radialBand a b := by
  obtain ⟨B,hB,heq⟩ := hS.1
  have Bmin := (extended_minimizer_iff B).mp ((lebesgue_minimizer_iff_borel_rep S B hB heq).mp hS)
  obtain ⟨r,hr,h1,_⟩ := exists_unit_rescaling B Bmin.2.1 Bmin.2.2.1
  have hU := (equivalent_unit h1).mp (isMinimizer_homothety r hr Bmin)
  obtain ⟨s,hs,_,hcase⟩ := rigid_parameter_of_weak (r • B) hU.1 h1 hU.2.2.1 hK
  have hle := hU.2.2.2 (unitAnnulus s) (unitAnnulus_admissible s).1 (unitAnnulus_mass s hs)
    (unitAnnulus_admissible s).2
  have hAE := hcase.resolve_right (not_lt.mpr hle)
  obtain ⟨a,b,ha,hab,hB',_⟩ := unitAnnulus_geometry (E:=E) s hs
  rw [hB'] at hAE
  let c:E := -(∫ x in r • B, x)
  change translateDomain (r • B) c =ᵐ[(volume:Measure E)] radialBand a b at hAE
  have H := scaled_ae r⁻¹ (inv_pos.mpr hr) hAE
  rw [scaled_translate,inv_smul_smul₀ hr.ne',homothety_band (inv_pos.mpr hr)] at H
  exact ⟨r⁻¹ • c,_,_,mul_nonneg (sq_nonneg _) ha,
    mul_lt_mul_of_pos_left hab (sq_pos_of_pos (inv_pos.mpr hr)),
    (translateDomain_ae_congr_haar S B _ heq).trans H⟩

theorem lebesgue_optimizer_exists_of_concavity (v:ℝ) (hv:0<v)
    (e:E) (he:‖e‖=1) (hK:∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃ a b : ℝ, 0≤a ∧ a<b ∧ volume (radialBand (E:=E) a b)=ENNReal.ofReal v ∧
      IsLebesgueMinimizer (radialBand (E:=E) a b) := by
  let β := unitvol (volume:Measure E)
  let w := v/β
  have hβ : 0<β := unitvol_pos volume
  have hw : 0<w := div_pos hv hβ
  let B := shell (E:=E) w 0
  have hB : volume B=ENNReal.ofReal v := by
    change volume (shell w 0)=ENNReal.ofReal v
    rw [shell_mass_eq volume w 0 hw le_rfl]
    congr 1; change β*(v/β)=v; field_simp [hβ.ne']
  obtain ⟨a,b,ha,hab,hm,ho⟩ := arbitrary_volume_optimizer_exists B
    (hB ▸ (ENNReal.ofReal_pos.mpr hv).ne') (hB ▸ ENNReal.ofReal_ne_top) hK (shell_variance_coercive e he hK)
  have hext := (extended_minimizer_iff _).mpr ho
  exact ⟨a,b,ha,hab,hm.trans hB,(lebesgue_minimizer_iff_borel_rep _ _ hext.1 .rfl).mpr hext⟩

/-- No external geometric or analytic input. In every dimension d≥3, at any fixed
positive volume, an optimizer exists and every optimizer among all Lebesgue-measurable
sets is a single translated ball or annulus, modulo null sets. -/
theorem steinerberger_annulus_or_ball (d:ℕ) (hd:3≤d) (v:ℝ) (hv:0<v) :
    (∃ a b:ℝ, 0≤a ∧ a<b ∧ volume (radialBand (E:=EuclideanSpace ℝ (Fin d)) a b)=ENNReal.ofReal v ∧
      IsLebesgueMinimizer (radialBand (E:=EuclideanSpace ℝ (Fin d)) a b)) ∧
    ∀ S:Set (EuclideanSpace ℝ (Fin d)), IsLebesgueMinimizer S →
      ∃ z:EuclideanSpace ℝ (Fin d), ∃ a b:ℝ, 0≤a ∧ a<b ∧ translateDomain S z =ᵐ[volume] radialBand a b := by
  let : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖=1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  exact ⟨lebesgue_optimizer_exists_of_concavity v hv e he (spherical_concavity_all d hd),
    fun S hS => annular_rigidity_of_concavity S hS (spherical_concavity_all d hd)⟩

/-- No assumed concavity or moments for the matching band: existence, uniqueness
up to a null set of the optimizing shape at the fixed moments, and actual distance variance.
Borel unit-volume formulation; the variance identity is extended to all volumes in the main theorem. -/
theorem steinerberger_fixed_centered_moment (d : ℕ) (hd:3≤d) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS:MeasurableSet S) (hu:volume S=1) (h2:IntegrableOn (fun x:EuclideanSpace ℝ (Fin d) => ‖x‖^2) S volume) :
    ∃ a b:ℝ, 0≤a ∧ a<b ∧ volume (radialBand (E:=EuclideanSpace ℝ (Fin d)) a b)=1 ∧
      (∫ x in radialBand (E:=EuclideanSpace ℝ (Fin d)) a b, ‖x‖^2) = (∫ x in centeredDomain S, ‖x‖^2) ∧
      ((centeredDomain S =ᵐ[volume] radialBand a b) ∨
       uniformDistanceVariance (radialBand (E:=EuclideanSpace ℝ (Fin d)) a b)<uniformDistanceVariance S) := by
  let : NeZero d := ⟨by omega⟩
  exact exists_dominating_annulus_rigid_of_weak S hS hu h2 (spherical_concavity_all d hd)

end DistanceVariance
#print axioms DistanceVariance.steinerberger_annulus_or_ball
#print axioms DistanceVariance.steinerberger_fixed_centered_moment
