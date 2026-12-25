module

public import problems.steinerberger_distance_variance.lean.AnnularRigidity

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def optimalShellParameters (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] : Set ℝ :=
  {s | 0≤s ∧ ∀ t:ℝ,0≤t → uniformDistanceVariance (unitAnnulus (E:=E) s) ≤ uniformDistanceVariance (unitAnnulus (E:=E) t)}

theorem parameter_is_global (hK:∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    {s:ℝ} (hs:0≤s) :
    IsLebesgueMinimizer (unitAnnulus (E:=E) s) ↔ s∈optimalShellParameters E := by
  let A:=unitAnnulus (E:=E) s
  have hm:MeasurableSet A:=(unitAnnulus_admissible s).1
  have hv:volume A=1:=unitAnnulus_mass s hs
  rw [lebesgue_minimizer_iff_borel_rep A A hm .rfl,extended_minimizer_iff,equivalent_unit hv]
  constructor
  · intro h
    exact ⟨hs,fun t ht=>h.2.2.2 _ (unitAnnulus_admissible t).1 (unitAnnulus_mass t ht) (unitAnnulus_admissible t).2⟩
  · intro h
    refine ⟨hm,hv,(unitAnnulus_admissible s).2,?_⟩
    intro T ht h1 h2
    obtain ⟨t,hp,hV⟩:=dominating_parameter T ht h1 h2 hK
    exact (h.2 t hp).trans hV

theorem parameters_compact (e:E) (he:‖e‖=1) (hK:∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    (optimalShellParameters E).Nonempty ∧ IsCompact (optimalShellParameters E) := by
  obtain ⟨c,hc,h⟩:=shell_variance_coercive e he hK
  obtain ⟨u,hu,hmin⟩ := parameter_attainment (E:=E) ⟨c,hc,h⟩
  let w:=unitWidth E
  let V:=fun t=>uniformDistanceVariance (unitAnnulus (E:=E) t)
  have hw:0<w:=inv_pos.mpr (unitvol_pos volume)
  have hw1:unitvol (volume:Measure E)*w=1:=mul_inv_cancel₀ (unitvol_pos volume).ne'
  have cont:ContinuousOn V (Ici 0):=shell_variance_continuousOn w hw hw1
  have con:Continuous (fun t:ℝ=>V (max t 0)) :=
    cont.comp_continuous (continuous_id.max continuous_const) (fun t=>le_max_right t 0)
  have setEq : optimalShellParameters E = Ici 0 ∩ {t:ℝ | V (max t 0)≤V u} := by
    ext t; constructor
    · rintro ⟨ht,hv⟩
      exact ⟨ht,by change V (max t 0)≤V u; rw [max_eq_left ht]; exact hv u hu⟩
    · rintro ⟨ht,(hh:V (max t 0)≤V u)⟩
      rw [max_eq_left ht] at hh
      exact ⟨ht,fun s hs=>hh.trans (hmin s hs)⟩
  have closed:IsClosed (optimalShellParameters E) := setEq ▸ (isClosed_Ici.inter (isClosed_le con continuous_const))
  obtain ⟨t,ht,htG⟩:=momentProfile_unbounded (volume:Measure E) w hw (V u/c)
  refine ⟨⟨u,hu,hmin⟩,isCompact_Icc.of_isClosed_subset (s:=Icc 0 t) closed ?_⟩
  intro s hs
  refine ⟨hs.1,le_of_not_gt (fun hts=>?_)⟩
  have hP := (momentProfile_strictMono (volume:Measure E) w hw) ht hs.1 hts
  have H := h s hs.1
  change c*(∫x in shell w s,‖x‖^2 ∂(volume:Measure E))≤V s at H
  rw [shell_second volume w s hw hs.1] at H
  have H' := (div_lt_iff₀ hc).mp (htG.trans hP)
  linarith only [H',H,show V s≤V u from hs.2 u hu]

/-- The nonempty compact minimizing subset of the explicit one-parameter family gives the
sharp extremizers, and every minimizing parameter is genuinely globally best over *all*
completed-Lebesgue-measurable domains, not only radial competitors. -/
theorem steinerberger_optimal_parameters (d:ℕ) (hd:3≤d) :
    (optimalShellParameters (EuclideanSpace ℝ (Fin d))).Nonempty ∧
    IsCompact (optimalShellParameters (EuclideanSpace ℝ (Fin d))) ∧
    ∀ s:ℝ,0≤s → (IsLebesgueMinimizer (unitAnnulus (E:=EuclideanSpace ℝ (Fin d)) s) ↔
      s∈optimalShellParameters (EuclideanSpace ℝ (Fin d))) := by
  let : NeZero d:=⟨by omega⟩
  let E:=EuclideanSpace ℝ (Fin d)
  obtain ⟨x,hx⟩:=exists_ne (0:E)
  let e:=‖x‖⁻¹ • x
  have he:‖e‖=1:=norm_smul_inv_norm (𝕜:=ℝ) hx
  obtain ⟨n,k⟩:=parameters_compact e he (spherical_concavity_all d hd)
  exact ⟨n,k,fun _ hs=>parameter_is_global (spherical_concavity_all d hd) hs⟩

end DistanceVariance
#print axioms DistanceVariance.steinerberger_optimal_parameters
