module
public import problems.melzak_right_cylinder.lean.MeasureBasic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section

namespace MelzakCylinder
open Set MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal Pointwise
noncomputable section
variable {n:ℕ}

theorem slab_isClosed (u:E n) (a b:ℝ) : IsClosed (slab u a b) :=
  isClosed_Icc.preimage (continuous_const.inner continuous_id)

/-- Restricting a second-moment integral to the outer part of a slab proves
the elementary Chebyshev bound with the exact normalizing volume. -/
theorem slab_tail_mass {K:Set (E n)} (hK:Body K)
    (hIso:CenteredSecondMoment K 1) {u:E n} (hu:‖u‖=1) :
    vol (K\slab u (-2) 2)≤vol K/4 := by
  let S:=slab u (-2) 2
  let T:=K\S
  let f : E n→ℝ:=fun x=>(inner ℝ u x)^2
  have hKm : MeasurableSet K:=hK.1.isClosed.measurableSet
  have hSm : MeasurableSet S:=(slab_isClosed u (-2) 2).measurableSet
  have hTm : MeasurableSet T:=MeasurableSet.diff hKm hSm
  have hTtop : volume T≠∞:=measure_ne_top_of_subset sdiff_subset hK.1.measure_ne_top
  have hfi : IntegrableOn f K volume := by
    exact ((continuous_const.inner continuous_id).pow 2).continuousOn.integrableOn_compact hK.1
  have hTfi : IntegrableOn f T volume:=hfi.mono_set sdiff_subset
  have hconst:IntegrableOn (fun _:E n=>(4:ℝ)) T volume:=integrableOn_const hTtop
  have hpoint : ∀x∈T,(4:ℝ)≤f x := by
    intro x hx
    have hh : ¬ inner ℝ u x∈Icc (-2:ℝ) 2 := hx.2
    have h' : inner ℝ u x < -2 ∨ 2 < inner ℝ u x := by
      by_cases h : inner ℝ u x < -2
      · exact Or.inl h
      · right
        by_contra hn
        exact hh ⟨le_of_not_gt h,le_of_not_gt hn⟩
    dsimp[f]
    rcases h' with h|h <;> nlinarith
  have houter : 4*vol T ≤ ∫ x in T,f x ∂volume := by
    calc
      _ = ∫ _x in T,(4:ℝ) ∂volume := by rw [integral_const]; simp [vol,smul_eq_mul,mul_comm]
      _ ≤ _ := setIntegral_mono_on hconst hTfi hTm hpoint
  have hmono : (∫ x in T,f x ∂volume)≤∫ x in K,f x ∂volume :=
    setIntegral_mono_set hfi (Filter.Eventually.of_forall fun x=>sq_nonneg _) (Filter.Eventually.of_forall fun x hx=>hx.1)
  have he : (∫ x in K,f x ∂volume)=vol K:=by
    simpa [f] using (hIso u hu).2
  rw [he] at hmono
  change vol T≤vol K/4
  linarith

/-- Removing the outer slab from any eroded subset loses no more than one
quarter of the original body's volume. -/
theorem slab_erosion_mass {K:Set (E n)} (hK:Body K)
    (hIso:CenteredSecondMoment K 1) {u:E n} (hu:‖u‖=1) (l:ℝ) :
    vol (erode K u l)-vol K/4 ≤ vol (erode K u l ∩ slab u (-2) 2) := by
  let Q:=erode K u l
  let S:=slab u (-2) 2
  have hQc : IsCompact Q:=hK.1.inter_right
    (hK.1.isClosed.preimage (continuous_id.add continuous_const))
  have hS : MeasurableSet S:=(slab_isClosed u (-2) 2).measurableSet
  have hsub : Q\S ⊆ K\S:=fun x hx=>⟨hx.1.1,hx.2⟩
  have htop : volume (K\S)≠∞:=measure_ne_top_of_subset sdiff_subset hK.1.measure_ne_top
  have hvol : vol (Q\S)≤vol (K\S):=measureReal_mono hsub htop
  have htail:=slab_tail_mass hK hIso hu
  have hsplit:=measureReal_inter_add_sdiff (μ:=volume) (s:=Q) hS hQc.measure_ne_top
  change vol (Q∩S)+vol (Q\S)=vol Q at hsplit
  change vol Q-vol K/4≤vol (Q∩S)
  change vol (K\S)≤vol K/4 at htail
  linarith

/-- Fubini over an actual perpendicular-coordinate slab. -/
theorem slab_volume_slices {Q:Set (E n)} (hQ:IsCompact Q) {u:E n} (hu:‖u‖=1) (a b:ℝ) :
    vol (Q∩slab u a b)=∫ s in Icc a b,area Q u s ∂volume := by
  have hQc:=hQ.inter_right (slab_isClosed u a b)
  have he (s:ℝ) : area (Q∩slab u a b) u s = (Icc a b).indicator (area Q u) s := by
    by_cases hs:s∈Icc a b
    · have hslice : slice (Q∩slab u a b) u s=slice Q u s := by
        ext y
        change ((y:E n)+s • u∈Q ∧ inner ℝ u ((y:E n)+s • u)∈Icc a b)↔((y:E n)+s • u∈Q)
        rw [height_coord hu]
        exact and_iff_left hs
      rw [Set.indicator_of_mem hs,area,hslice]
      rfl
    · have hslice : slice (Q∩slab u a b) u s=∅ := by
        ext y
        change ((y:E n)+s • u∈Q ∧ inner ℝ u ((y:E n)+s • u)∈Icc a b)↔ (y∈(∅:Set (Perp u)))
        rw [height_coord hu]
        simp only [hs,and_false,mem_empty_iff_false]
      rw [Set.indicator_of_notMem hs,area,hslice,vol,measureReal_empty]
  rw [vol_slices hQc hu,←integral_indicator isClosed_Icc.measurableSet]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

/-- An actual section attains at least the slab-average area, without needing
a regularity assumption on the section-volume function beyond integrability. -/
theorem slice_average {Q:Set (E n)} (hQ:IsCompact Q) {u:E n} (hu:‖u‖=1)
    {a b:ℝ} (hab:a<b) :
    ∃s∈Icc a b,vol (Q∩slab u a b)≤(b-a)*area Q u s := by
  have hμ : volume (Icc a b)≠0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have htop : volume (Icc a b)≠∞:=isCompact_Icc.measure_ne_top
  obtain ⟨s,hs,hmean⟩:=exists_setAverage_le hμ htop (area_integrable hQ hu).integrableOn
  rw [setAverage_eq,Real.volume_real_Icc_of_le hab.le,←slab_volume_slices hQ hu a b] at hmean
  change (b-a)⁻¹*vol (Q∩slab u a b)≤area Q u s at hmean
  refine ⟨s,hs,?_⟩
  have hh:=mul_le_mul_of_nonneg_left hmean (sub_pos.mpr hab).le
  rwa [←mul_assoc,mul_inv_cancel₀ (sub_pos.mpr hab).ne',one_mul] at hh

end
end MelzakCylinder
