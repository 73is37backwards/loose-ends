module

public import problems.steinerberger_sphere_sequence.lean.Support.GlobalReduction

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Filter DistanceVariance.AnnulusMoments ProbabilityTheory
open scoped Topology NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

private lemma ne_radius_ae (r : ℝ) : ∀ᵐ x : E ∂volume, ‖x‖ ≠ r := by
  rw [ae_iff]
  simpa [Metric.sphere,dist_zero_right] using ((volume : Measure E).addHaar_sphere (0:E) r)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma band_eventually {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (t : ℝ) (x : E) (ha : ‖x‖ ≠ A t) (hb : ‖x‖ ≠ B t) :
    ∀ᶠ s in 𝓝 t, (x ∈ band (A s) (B s) ↔ x ∈ band (A t) (B t)) := by
  have h1 : ∀ᶠ s in 𝓝 t, (A s ≤ ‖x‖ ↔ A t ≤ ‖x‖) := by
    rcases lt_or_gt_of_ne ha with h|h
    · filter_upwards [hA.continuousAt.eventually (lt_mem_nhds h)] with s hs
      simp [not_le.mpr h,not_le.mpr hs]
    · filter_upwards [hA.continuousAt.eventually (gt_mem_nhds h)] with s hs
      simp [h.le,hs.le]
  have h2 : ∀ᶠ s in 𝓝 t, (‖x‖ ≤ B s ↔ ‖x‖ ≤ B t) := by
    rcases lt_or_gt_of_ne hb with h|h
    · filter_upwards [hB.continuousAt.eventually (lt_mem_nhds h)] with s hs
      simp [h.le,hs.le]
    · filter_upwards [hB.continuousAt.eventually (gt_mem_nhds h)] with s hs
      simp [not_le.mpr h,not_le.mpr hs]
  filter_upwards [h1,h2] with s h1 h2
  exact and_congr h1 h2

/-- A continuous pair observable integrated against both moving annular
indicators depends continuously on both radius endpoints, even at inner
radius zero. Radial level sets are null, and locally all bands lie in a
fixed compact box, making dominated convergence applicable. -/
theorem continuous_band_pair (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B)
    (f : E × E → ℝ) (hf : Continuous f) :
    Continuous (fun t => ∫ z in (band (A t) (B t)) ×ˢ (band (A t) (B t)), f z
      ∂(volume : Measure E).prod volume) := by
  classical
  let μ : Measure (E × E) := (volume : Measure E).prod volume
  let T (t : ℝ) : Set E := band (A t) (B t)
  let D (t : ℝ) := T t ×ˢ T t
  have hd (t : ℝ) : MeasurableSet (D t) := (band_closed _ _).measurableSet.prod (band_closed _ _).measurableSet
  have H (t : ℝ) : (∫ z in D t, f z ∂μ) = ∫ z, (D t).indicator f z ∂μ := (integral_indicator (hd t)).symm
  change Continuous (fun t => ∫ z in D t, f z ∂μ)
  simp_rw [H]; rw [continuous_iff_continuousAt]
  intro t
  let R := B t + 1
  let K := closedBall (0:E) R ×ˢ closedBall (0:E) R
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hkm := hK.measurableSet
  let bound := K.indicator (fun z => ‖f z‖)
  apply continuousAt_of_dominated (bound := bound)
  · exact .of_forall fun s => (hf.measurable.indicator (hd s)).aestronglyMeasurable
  · have hh : B t < R := by dsimp [R]; linarith
    filter_upwards [hB.continuousAt.eventually (gt_mem_nhds hh)] with s hs
    apply ae_of_all; intro z
    have hz : D s ⊆ K := by
      intro w hw
      have h1 := hw.1.2.trans hs.le
      have h2 := hw.2.2.trans hs.le
      exact ⟨by simpa [mem_closedBall,dist_zero_right] using h1,by simpa [mem_closedBall,dist_zero_right] using h2⟩
    by_cases hw : z ∈ D s
    · simp [bound,hw,hz hw]
    · simp only [indicator_of_notMem hw,norm_zero]
      exact indicator_nonneg (fun x _ => norm_nonneg (f x)) _
  · exact (hf.norm.continuousOn.integrableOn_compact hK).integrable_indicator hkm
  · have ha1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae (ne_radius_ae (E := E) (A t))
    have hb1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae (ne_radius_ae (E := E) (B t))
    have ha2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae (ne_radius_ae (E := E) (A t))
    have hb2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae (ne_radius_ae (E := E) (B t))
    filter_upwards [ha1,hb1,ha2,hb2] with z h1 h2 h3 h4
    apply (show ContinuousAt (fun _ : ℝ => (D t).indicator f z) t from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [band_eventually hA hB t z.1 h1 h2,band_eventually hA hB t z.2 h3 h4] with s hs1 hs2
    have hj : z ∈ D s ↔ z ∈ D t := and_congr hs1 hs2
    by_cases ht : z ∈ D t <;> simp [ht,hj]

/-- At fixed mass one, the variance of a single annulus is continuous as
a function of its inner radius raised to the ambient dimension. -/
theorem shell_variance_continuousOn (w : ℝ) (hw : 0 < w)
    (hw1 : unitvol (volume : Measure E) * w = 1) :
    ContinuousOn (fun s => uniformDistanceVariance (shell (E := E) w s)) (Ici 0) := by
  let A := radius (dimension E)
  let B := fun s => A (s+w)
  have hA : Continuous A := Real.continuous_rpow_const (by positivity)
  have hB : Continuous B := hA.comp (continuous_id.add continuous_const)
  let f : E × E → ℝ := fun z => dist z.1 z.2
  have hc : Continuous f := by unfold f; fun_prop
  let P : Measure (E × E) := (volume : Measure E).prod volume
  let D := fun s => (band (E := E) (A s) (B s)) ×ˢ (band (E := E) (A s) (B s))
  have h1 : Continuous (fun s => ∫ z in D s, f z ∂P) := continuous_band_pair _ _ hA hB f hc
  have h2 : Continuous (fun s => ∫ z in D s, (f z)^2 ∂P) := continuous_band_pair _ _ hA hB _ (hc.pow 2)
  apply (h2.sub (h1.pow 2)).continuousOn.congr
  intro s hs
  let T := shell (E := E) w s
  have hu : volume T = 1 := by rw [show T = shell w s from rfl, shell_mass_eq volume w s hw hs,hw1,ENNReal.ofReal_one]
  let ρ := (volume : Measure E).restrict T
  have : IsProbabilityMeasure ρ := ⟨by simpa [ρ] using hu⟩
  have heq : ρ.prod ρ = P.restrict (D s) := Measure.prod_restrict _ _
  have hsq : Integrable (fun z => f z^2) (ρ.prod ρ) := by
    rw [heq]
    exact (hc.pow 2).continuousOn.integrableOn_compact ((band_compact _ _).prod (band_compact _ _))
  change variance f (ρ.prod ρ) = _
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hsq),heq]
  rfl

end DistanceVariance
#print axioms DistanceVariance.shell_variance_continuousOn
