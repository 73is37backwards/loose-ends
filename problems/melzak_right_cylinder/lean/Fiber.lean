module
public import problems.melzak_right_cylinder.lean.MeasureBasic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped Pointwise ENNReal
noncomputable section

variable {n : ℕ}

theorem fiber_convex {K : Set (E n)} (hK : Convex ℝ K) (u : E n) (y : Perp u) :
    Convex ℝ (fiber K u y) := by
  intro a ha b hb r s hr hs hrs
  change (y : E n) + (r * a + s * b) • u ∈ K
  have h := hK ha hb hr hs hrs
  change r • ((y : E n) + a • u) + s • ((y : E n) + b • u) ∈ K at h
  have he : r • ((y : E n) + a • u) + s • ((y : E n) + b • u) =
      (y : E n) + (r*a + s*b) • u := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    calc
      _ = (r • (y : E n) + s • (y : E n)) + (r*a) • u + (s*b) • u := by abel
      _ = _ := by rw [← add_smul, hrs, one_smul]; abel
  rwa [he] at h

theorem fiber_interval {K : Set (E n)} (hK : Body K) {u : E n} (hu : ‖u‖ = 1)
    {y : Perp u} (hy : y ∈ projection K u) : ∃ a b : ℝ, a ≤ b ∧ fiber K u y = Icc a b := by
  have hc := fiber_compact hK.1 hu y
  obtain ⟨a,ha⟩ := hc.exists_isLeast hy
  obtain ⟨b,hb⟩ := hc.exists_isGreatest hy
  refine ⟨a,b,ha.2 hb.1,subset_antisymm ?_ ?_⟩
  · exact fun _ hx => ⟨ha.2 hx, hb.2 hx⟩
  · exact (fiber_convex hK.2.1 u y).ordConnected.out ha.1 hb.1

theorem fiber_segment {K : Set (E n)} (u : E n) (t : ℝ) (y : Perp u) :
    fiber (K + segment u (-t) t) u y = fiber K u y + Icc (-t) t := by
  ext s; constructor
  · rintro ⟨x,hx,z,⟨b,hb,rfl⟩,he⟩
    refine ⟨s-b, ?_, b, hb, by ring⟩
    change (y : E n) + (s-b) • u ∈ K
    have he' : (y : E n) + (s - b) • u = x := by
      rw [sub_smul, ← add_sub_assoc, ← he, add_sub_cancel_right]
    rwa [he']
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨(y : E n)+a•u,ha,b•u,⟨b,hb,rfl⟩,?_⟩
    change (y : E n) + a•u + b•u = (y : E n) + (a+b)•u
    rw [add_smul, add_assoc]

theorem fiber_erosion {K : Set (E n)} (u : E n) (l : ℝ) (y : Perp u) :
    fiber (erode K u l) u y = {s | s ∈ fiber K u y ∧ s+l ∈ fiber K u y} := by
  ext s; simp only [fiber, erode, mem_ofPred_eq, add_smul, ← add_assoc]

theorem erode_isCompact {K : Set (E n)} (hK : IsCompact K) (u : E n) (l : ℝ) :
    IsCompact (erode K u l) := by
  change IsCompact (K ∩ (fun x => x + l • u) ⁻¹' K)
  exact hK.inter_right (hK.isClosed.preimage (continuous_id.add continuous_const))

theorem fiber_segment_vol {K : Set (E n)} (hK : Body K) {u : E n} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (y : Perp u) :
    vol (fiber (K+segment u (-t) t) u y) =
      vol (fiber K u y) + (projection K u).indicator (fun _ => 2*t) y := by
  rw [fiber_segment]
  by_cases hy : y ∈ projection K u
  · obtain ⟨a,b,hab,he⟩ := fiber_interval hK hu hy
    rw [indicator_of_mem hy, he, Icc_add_Icc hab (by linarith : -t ≤ t)]
    unfold vol
    rw [Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le (by linarith)]
    ring
  · have he : fiber K u y = ∅ := by
      exact not_nonempty_iff_eq_empty.mp hy
    rw [he, empty_add, indicator_of_notMem hy]
    simp [vol]

theorem fiber_erosion_vol {K : Set (E n)} (hK : Body K) {u : E n} (hu : ‖u‖ = 1)
    {l : ℝ} (hl : 0 ≤ l) (y : Perp u) :
    vol (fiber K u y) - (projection K u).indicator (fun _ => l) y ≤
      vol (fiber (erode K u l) u y) := by
  rw [fiber_erosion]
  by_cases hy : y ∈ projection K u
  · obtain ⟨a,b,hab,he⟩ := fiber_interval hK hu hy
    rw [indicator_of_mem hy, he]
    have he' : {s | s ∈ Icc a b ∧ s+l ∈ Icc a b} = Icc a (b-l) := by
      ext s; simp only [mem_ofPred_eq, mem_Icc]; constructor
      · rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩; exact ⟨ha, by linarith⟩
      · rintro ⟨ha,hb⟩; exact ⟨⟨ha,by linarith⟩,⟨by linarith, by linarith⟩⟩
    rw [he', vol, vol, Real.volume_real_Icc_of_le hab, Real.volume_real_Icc]
    exact le_trans (by linarith : b - a - l ≤ b - l - a) (le_max_left _ _)
  · have he : fiber K u y = ∅ := not_nonempty_iff_eq_empty.mp hy
    rw [he, indicator_of_notMem hy]
    simp only [vol, measureReal_empty, sub_zero, measureReal_nonneg]

theorem segment_vol {K : Set (E n)} (hK : Body K) {u : E n} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) : vol (K+segment u (-t) t) = vol K + 2*t*projectionArea K u := by
  rw [vol_fibers (segment_body hK ht).1 hu, vol_fibers hK.1 hu]
  simp_rw [fiber_segment_vol hK hu ht]
  have hp := projection_compact hK.1 hu
  rw [integral_add (fiber_integrable hK.1 hu)
      ((integrable_indicator_iff hp.isClosed.measurableSet).mpr (integrableOn_const hp.measure_ne_top)),
    integral_indicator_const _ hp.isClosed.measurableSet]
  unfold projectionArea vol
  rw [smul_eq_mul, mul_comm (volume.real (projection K u))]

theorem erosion_vol {K : Set (E n)} (hK : Body K) {u : E n} (hu : ‖u‖ = 1)
    {l : ℝ} (hl : 0 ≤ l) : vol K - l*projectionArea K u ≤ vol (erode K u l) := by
  rw [vol_fibers (erode_isCompact hK.1 u l) hu, vol_fibers hK.1 hu]
  have hp := projection_compact hK.1 hu
  have hi : Integrable ((projection K u).indicator (fun _ => l)) :=
    (integrable_indicator_iff hp.isClosed.measurableSet).mpr (integrableOn_const hp.measure_ne_top)
  have h := integral_mono ((fiber_integrable hK.1 hu).sub hi)
    (fiber_integrable (erode_isCompact hK.1 u l) hu) (fiber_erosion_vol hK hu hl)
  change (∫ x : Perp u, vol (fiber K u x) - (projection K u).indicator (fun _ => l) x) ≤ _ at h
  rw [integral_sub (fiber_integrable hK.1 hu) hi, integral_indicator_const _ hp.isClosed.measurableSet] at h
  unfold projectionArea vol
  rwa [smul_eq_mul, mul_comm (volume.real (projection K u))] at h

end
end MelzakCylinder
