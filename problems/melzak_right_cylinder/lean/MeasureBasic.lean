module
public import problems.melzak_right_cylinder.lean.Fubini
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
@[expose] public section

namespace MelzakCylinder

open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise ENNReal
noncomputable section

variable {n : ℕ}

theorem vol_nonneg {F : Type*} [MeasureSpace F] (K : Set F) : 0 ≤ vol K :=
  measureReal_nonneg

theorem vol_pos {K : Set (E n)} (hK : Body K) : 0 < vol K := by
  exact ENNReal.toReal_pos (measure_pos_of_nonempty_interior volume hK.2.2).ne'
    hK.1.measure_ne_top

theorem vol_mono_compact {F : Type*} [TopologicalSpace F] [MeasureSpace F]
    [IsFiniteMeasureOnCompacts (volume : Measure F)] {A B : Set F}
    (hB : IsCompact B) (hAB : A ⊆ B) : vol A ≤ vol B :=
  measureReal_mono hAB hB.measure_ne_top

theorem area_mono {A B : Set (E n)} {u : E n} {s : ℝ} (hB : IsCompact B)
    (hAB : A ⊆ B) (hu : ‖u‖ = 1) : area A u s ≤ area B u s :=
  vol_mono_compact (slice_compact hB hu s) (fun _ hx => hAB hx)

theorem projection_mono {A B : Set (E n)} {u : E n} (hB : IsCompact B)
    (hAB : A ⊆ B) (hu : ‖u‖ = 1) : projectionArea A u ≤ projectionArea B u := by
  apply vol_mono_compact (projection_compact hB hu)
  rintro y ⟨s,hs⟩
  exact ⟨s, hAB hs⟩

theorem projection_pos {K : Set (E n)} (hK : Body K) {u : E n}
    (hu : ‖u‖ = 1) : 0 < projectionArea K u := by
  obtain ⟨x,hx⟩ := hK.2.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨y,hy⟩ := coord_repr hu x
  have hsub : Metric.ball y r ⊆ projection K u := by
    intro z hz
    refine ⟨inner ℝ u x, hball ?_⟩
    rw [Metric.mem_ball] at hz ⊢
    calc
      dist ((z : E n) + inner ℝ u x • u) x =
          dist ((z : E n) + inner ℝ u x • u) ((y : E n) + inner ℝ u x • u) :=
        congrArg (dist ((z : E n) + inner ℝ u x • u)) hy
      _ = dist (z : E n) (y : E n) := dist_add_right _ _ _
      _ < r := hz
  exact ENNReal.toReal_pos ((IsOpen.measure_pos (volume : Measure (Perp u)) Metric.isOpen_ball
    ⟨y, Metric.mem_ball_self hr⟩).trans_le (measure_mono hsub)).ne'
    (projection_compact hK.1 hu).measure_ne_top

theorem segment_compact (u : E n) (a b : ℝ) : IsCompact (segment u a b) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

theorem segment_convex (u : E n) (a b : ℝ) : Convex ℝ (segment u a b) := by
  exact (convex_Icc a b).linear_image ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight u)

theorem segment_body {K : Set (E n)} (hK : Body K) {u : E n} {t : ℝ}
    (ht : 0 ≤ t) : Body (K + segment u (-t) t) := by
  have h0 : (0 : E n) ∈ segment u (-t) t := ⟨0, ⟨by linarith, ht⟩, zero_smul ℝ u⟩
  have hs : K ⊆ K + segment u (-t) t := fun x hx => ⟨x,hx,0,h0,add_zero x⟩
  exact ⟨hK.1.add (segment_compact u _ _), hK.2.1.add (segment_convex u _ _),
    hK.2.2.mono (interior_mono hs)⟩

theorem homothety_compact {K : Set (E n)} (hK : IsCompact K) (c : E n) (r : ℝ) :
    IsCompact (homothety K c r) :=
  hK.image (by fun_prop)

theorem homothety_vol_gen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (K : Set F) (c : F) (r : ℝ)
    (hr : 0 ≤ r) : vol ((fun x => c + r • x) '' K) = r ^ Module.finrank ℝ F * vol K := by
  have h : (fun x : F => c + r • x) '' K = (fun y : F => y + c) '' (r • K) := by
    rw [← image_smul, image_image]
    congr 1; funext x; exact add_comm _ _
  rw [h, vol, measureReal_def, image_add_right, measure_preimage_add_right,
    addHaar_smul_of_nonneg volume hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

theorem homothety_vol (K : Set (E n)) (c : E n) (r : ℝ) (hr : 0 ≤ r) :
    vol (homothety K c r) = r ^ n * vol K := by
  rw [homothety, homothety_vol_gen K c r hr]
  simp

theorem affine_vol (K : Set (E n)) (T : E n ≃ₗ[ℝ] E n) (c : E n) :
    vol (affineImage K T c) = |LinearMap.det (T : E n →ₗ[ℝ] E n)| * vol K := by
  have he : affineImage K T c = (fun y : E n => y + c) '' (T '' K) := by
    unfold affineImage
    rw [image_image]
    congr 1; funext x; exact add_comm _ _
  rw [he, vol, measureReal_def, image_add_right, measure_preimage_add_right]
  change (volume ((T : E n →ₗ[ℝ] E n) '' K)).toReal = _
  rw [addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem affine_body {K : Set (E n)} (hK : Body K) (T : E n ≃ₗ[ℝ] E n) (c : E n) :
    Body (affineImage K T c) := by
  let f : E n ≃ₜ E n := T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft c)
  have hf : (f : E n → E n) = fun x => c + T x := rfl
  have he : affineImage K T c = f '' K := by rw [hf]; rfl
  refine ⟨by rw [he]; exact hK.1.image f.continuous, ?_, ?_⟩
  · unfold affineImage
    exact hK.2.1.affine_image ((AffineMap.const ℝ (E n) c) + T.toLinearMap.toAffineMap)
  · rw [he, ← f.image_interior]
    exact hK.2.2.image f

theorem perp_finrank {u : E n} (hu : ‖u‖ = 1) : Module.finrank ℝ (Perp u) = n - 1 := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn] at h
  have h' : Module.finrank ℝ (E n) = n := by simp
  rw [h'] at h
  unfold Perp
  omega

end
end MelzakCylinder
