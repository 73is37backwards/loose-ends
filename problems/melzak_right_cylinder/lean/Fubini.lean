module
public import problems.melzak_right_cylinder.lean.Coordinates
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped Pointwise ENNReal
noncomputable section

variable {n : ℕ}

def coordSet (K : Set (E n)) (u : E n) (hu : ‖u‖ = 1) : Set (Perp u × ℝ) :=
  coordEquiv u hu ⁻¹' K

theorem coordSet_compact {K : Set (E n)} (hK : IsCompact K) {u : E n}
    (hu : ‖u‖ = 1) : IsCompact (coordSet K u hu) := by
  have h : Continuous ((coordEquiv u hu).symm : E n → Perp u × ℝ) := by
    change Continuous (fun x => WithLp.ofLp ((coordIso u hu).symm x))
    exact WithLp.prod_continuous_ofLp 2 _ _ |>.comp (coordIso u hu).symm.continuous
  unfold coordSet
  have he : (coordEquiv u hu).symm '' K = (coordEquiv u hu) ⁻¹' K := by
    exact (coordEquiv u hu).image_symm_eq_preimage K
  rw [← he]
  exact hK.image h

theorem coordSet_measurable {K : Set (E n)} (hK : MeasurableSet K) {u : E n}
    (hu : ‖u‖ = 1) : MeasurableSet (coordSet K u hu) :=
  (coordEquiv u hu).measurable hK

@[simp] theorem mem_coordSet {K : Set (E n)} {u : E n} (hu : ‖u‖ = 1)
    (p : Perp u × ℝ) : p ∈ coordSet K u hu ↔ (p.1 : E n) + p.2 • u ∈ K := by
  simp [coordSet]

theorem fiber_compact {K : Set (E n)} (hK : IsCompact K) {u : E n}
    (hu : ‖u‖ = 1) (y : Perp u) : IsCompact (fiber K u y) := by
  have he : fiber K u y = Prod.snd '' (coordSet K u hu ∩ {p | p.1 = y}) := by
    ext s; constructor
    · intro hs
      exact ⟨(y,s), ⟨(mem_coordSet hu (y,s)).mpr hs, rfl⟩, rfl⟩
    · rintro ⟨⟨a,b⟩,⟨hp,ha⟩,hb⟩
      change a = y at ha
      change b = s at hb
      subst a; subst b
      exact (mem_coordSet hu (y,s)).mp hp
  rw [he]
  exact ((coordSet_compact hK hu).inter_right (isClosed_eq continuous_fst continuous_const)).image
    continuous_snd

theorem slice_compact {K : Set (E n)} (hK : IsCompact K) {u : E n}
    (hu : ‖u‖ = 1) (s : ℝ) : IsCompact (slice K u s) := by
  have he : slice K u s = Prod.fst '' (coordSet K u hu ∩ {p | p.2 = s}) := by
    ext y; constructor
    · intro hy
      exact ⟨(y,s), ⟨(mem_coordSet hu (y,s)).mpr hy, rfl⟩, rfl⟩
    · rintro ⟨⟨a,b⟩,⟨hp,hb⟩,ha⟩
      change a = y at ha
      change b = s at hb
      subst a; subst b
      exact (mem_coordSet hu (y,s)).mp hp
  rw [he]
  exact ((coordSet_compact hK hu).inter_right (isClosed_eq continuous_snd continuous_const)).image
    continuous_fst

theorem projection_compact {K : Set (E n)} (hK : IsCompact K) {u : E n}
    (hu : ‖u‖ = 1) : IsCompact (projection K u) := by
  have he : projection K u = Prod.fst '' coordSet K u hu := by
    ext y; constructor
    · rintro ⟨s,hs⟩
      exact ⟨(y,s), (mem_coordSet hu (y,s)).mpr hs, rfl⟩
    · rintro ⟨⟨a,b⟩,hp,ha⟩
      change a = y at ha
      subst a
      exact ⟨b, (mem_coordSet hu (y,b)).mp hp⟩
  rw [he]
  exact (coordSet_compact hK hu).image continuous_fst

theorem volume_fibers {K : Set (E n)} (hK : MeasurableSet K) {u : E n}
    (hu : ‖u‖ = 1) : volume K = ∫⁻ y : Perp u, volume (fiber K u y) := by
  have h := (coordMeasurePreserving u hu).measure_preimage hK.nullMeasurableSet
  change (volume : Measure (Perp u × ℝ)) (coordSet K u hu) = volume K at h
  rw [← h]
  change ((volume : Measure (Perp u)).prod (volume : Measure ℝ)) _ = _
  rw [Measure.prod_apply (coordSet_measurable hK hu)]
  congr 1; funext y; congr 1; ext s; exact mem_coordSet hu (y,s)

theorem volume_slices {K : Set (E n)} (hK : MeasurableSet K) {u : E n}
    (hu : ‖u‖ = 1) : volume K = ∫⁻ s : ℝ, volume (slice K u s) := by
  have h := (coordMeasurePreserving u hu).measure_preimage hK.nullMeasurableSet
  change (volume : Measure (Perp u × ℝ)) (coordSet K u hu) = volume K at h
  rw [← h]
  change ((volume : Measure (Perp u)).prod (volume : Measure ℝ)) _ = _
  rw [Measure.prod_apply_symm (coordSet_measurable hK hu)]
  congr 1; funext s; congr 1; ext y; exact mem_coordSet hu (y,s)

theorem fiber_volume_measurable {K : Set (E n)} (hK : MeasurableSet K) {u : E n}
    (hu : ‖u‖ = 1) : Measurable (fun y : Perp u => volume (fiber K u y)) := by
  convert measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) (coordSet_measurable hK hu) using 1
  ext y; congr 1; ext s; exact (mem_coordSet hu (y,s)).symm

theorem slice_volume_measurable {K : Set (E n)} (hK : MeasurableSet K) {u : E n}
    (hu : ‖u‖ = 1) : Measurable (fun s : ℝ => volume (slice K u s)) := by
  convert measurable_measure_prodMk_right (μ := (volume : Measure (Perp u))) (coordSet_measurable hK hu) using 1
  ext s; congr 1; ext y; exact (mem_coordSet hu (y,s)).symm

theorem vol_fibers {K : Set (E n)} (hK : IsCompact K) {u : E n}
    (hu : ‖u‖ = 1) : vol K = ∫ y : Perp u, vol (fiber K u y) := by
  rw [vol, measureReal_def, volume_fibers hK.isClosed.measurableSet hu]
  symm
  exact integral_toReal (fiber_volume_measurable hK.isClosed.measurableSet hu).aemeasurable
    (Filter.Eventually.of_forall fun y => (fiber_compact hK hu y).measure_lt_top)

theorem vol_slices {K : Set (E n)} (hK : IsCompact K) {u : E n}
    (hu : ‖u‖ = 1) : vol K = ∫ s : ℝ, area K u s := by
  rw [vol, measureReal_def, volume_slices hK.isClosed.measurableSet hu]
  symm
  exact integral_toReal (slice_volume_measurable hK.isClosed.measurableSet hu).aemeasurable
    (Filter.Eventually.of_forall fun s => (slice_compact hK hu s).measure_lt_top)

theorem fiber_integrable {K : Set (E n)} (hK : IsCompact K) {u : E n}
    (hu : ‖u‖ = 1) : Integrable (fun y : Perp u => vol (fiber K u y)) := by
  apply integrable_toReal_of_lintegral_ne_top (fiber_volume_measurable hK.isClosed.measurableSet hu).aemeasurable
  rw [← volume_fibers hK.isClosed.measurableSet hu]
  exact hK.measure_ne_top

theorem area_integrable {K : Set (E n)} (hK : IsCompact K) {u : E n}
    (hu : ‖u‖ = 1) : Integrable (fun s : ℝ => area K u s) := by
  apply integrable_toReal_of_lintegral_ne_top (slice_volume_measurable hK.isClosed.measurableSet hu).aemeasurable
  rw [← volume_slices hK.isClosed.measurableSet hu]
  exact hK.measure_ne_top

end
end MelzakCylinder
