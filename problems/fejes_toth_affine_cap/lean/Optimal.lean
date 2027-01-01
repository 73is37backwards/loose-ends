module
public import problems.fejes_toth_affine_cap.lean.Core
public import problems.fejes_toth_affine_cap.lean.Witness
@[expose] public section

noncomputable section

namespace FejesCap
open MeasureTheory Set

/-- The profile is a global maximizer for every competing slope of equal volume. -/
theorem matched_volume_optimal {H s : ℝ} {g : ℝ → ℝ} (hH : 0 < H) (hs : 0 < s)
    (hg : Admissible H g) (hm : volumeIntegral g = volumeIntegral (profile H s)) :
    areaIntegral g ≤ areaIntegral (profile H s) := by
  have h := integrated_majorant hH hs hg
  rw [hm, volumeIntegral_profile H hs, rootIntegral_eval hs] at h
  have he : H * s ^ 2 - 3 * (s ^ 2 - 1) * (H * s * (s + 2) / (3 * (s + 1) ^ 2)) +
      2 * (H * s) * (1 / (s + 1)) = 4 * (H * s) / (s + 1) := by
    field_simp [show s + 1 ≠ 0 by linarith]
    ring
  rw [he] at h
  rw [areaIntegral_profile hH.le hs]
  have hA := Real.sqrt_pos.2 (mul_pos hH hs)
  have hsq := Real.sq_sqrt (mul_pos hH hs).le
  apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.sqrt (H * s) by positivity)
  calc
    _ ≤ 4 * (H * s) / (s + 1) := h
    _ = _ := by field_simp [show s + 1 ≠ 0 by linarith]; nlinarith

lemma coneVolume_pos {H : ℝ} (hH : 0 < H) : 0 < coneVolume H := by unfold coneVolume; positivity

noncomputable def capParameter (H V : ℝ) : ℝ :=
  1 / Real.sqrt (1 - V / coneVolume H) - 1

lemma capParameter_pos {H V : ℝ} (hH : 0 < H) (hV : 0 < V) (hlt : V < coneVolume H) :
    0 < capParameter H V := by
  have hW := coneVolume_pos hH
  have hu0 : 0 < V / coneVolume H := div_pos hV hW
  have hu1 : V / coneVolume H < 1 := (div_lt_one hW).2 hlt
  have ht0 : 0 < Real.sqrt (1 - V / coneVolume H) := Real.sqrt_pos.2 (sub_pos.mpr hu1)
  have ht1 : Real.sqrt (1 - V / coneVolume H) < 1 := by
    have ht2 := Real.sq_sqrt (sub_nonneg.mpr hu1.le)
    nlinarith [sq_nonneg (Real.sqrt (1 - V / coneVolume H) - 1)]
  unfold capParameter
  exact sub_pos.mpr ((lt_div_iff₀ ht0).2 (by linarith))

lemma capParameter_relation {H V : ℝ} (hH : 0 < H) (hV : 0 < V) (hlt : V < coneVolume H) :
    V / coneVolume H = capParameter H V * (capParameter H V + 2) / (capParameter H V + 1) ^ 2 := by
  have hW := coneVolume_pos hH
  have hu1 : V / coneVolume H < 1 := (div_lt_one hW).2 hlt
  let t := Real.sqrt (1 - V / coneVolume H)
  have ht0 : 0 < t := Real.sqrt_pos.2 (sub_pos.mpr hu1)
  have htsq : t ^ 2 = 1 - V / coneVolume H := Real.sq_sqrt (sub_nonneg.mpr hu1.le)
  have hs := capParameter_pos hH hV hlt
  have he : capParameter H V + 1 = 1 / t := by unfold capParameter t; ring
  calc
    _ = 1 - t ^ 2 := by linarith
    _ = _ := by
      have he' : capParameter H V = 1 / t - 1 := by unfold capParameter t; rfl
      rw [he', show 1 / t - 1 + 1 = 1 / t by ring]
      field_simp [ht0.ne']
      ring

lemma capVolume_profile_match {H V : ℝ} (hH : 0 < H) (hV : 0 < V) (hlt : V < coneVolume H) :
    capVolume (profile H (capParameter H V)) = V := by
  let s := capParameter H V
  have hs : 0 < s := capParameter_pos hH hV hlt
  have he := capParameter_relation hH hV hlt
  have he' := (div_eq_iff (coneVolume_pos hH).ne').1 he
  unfold capVolume
  rw [volumeIntegral_profile H hs]
  change V = s * (s + 2) / (s + 1) ^ 2 * coneVolume H at he'
  rw [he']
  unfold coneVolume
  field_simp [show s + 1 ≠ 0 by linarith]

/-- The exact maximum squared affine area, in terms of cone and cap volumes. -/
noncomputable def sharpSquared (W V : ℝ) : ℝ :=
  12 * Real.pi * (Real.sqrt (W * (W - V)) - (W - V))

lemma sharp_value_profile {H V : ℝ} (hH : 0 < H) (hV : 0 < V) (hlt : V < coneVolume H) :
    capArea (profile H (capParameter H V)) ^ 2 = sharpSquared (coneVolume H) V := by
  let W := coneVolume H
  let s := capParameter H V
  let t := Real.sqrt (1 - V / W)
  have hW : 0 < W := coneVolume_pos hH
  have hs : 0 < s := capParameter_pos hH hV hlt
  have hu : V / W < 1 := (div_lt_one hW).2 hlt
  have ht0 : 0 < t := Real.sqrt_pos.2 (sub_pos.mpr hu)
  have ht2 : t ^ 2 = 1 - V / W := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have hdef : s = 1 / t - 1 := rfl
  have hvol : W - V = W * t ^ 2 := by rw [ht2]; field_simp [hW.ne']
  have hroot : Real.sqrt (W * (W - V)) = W * t := by
    have hn : 0 ≤ W * t := mul_nonneg hW.le ht0.le
    have he : W * (W - V) = (W * t) ^ 2 := by rw [hvol]; ring
    rw [he, Real.sqrt_sq hn]
  unfold capArea sharpSquared
  rw [areaIntegral_profile hH.le hs]
  change (2 * Real.pi * (Real.sqrt (H * s) / (s + 1))) ^ 2 =
    12 * Real.pi * (Real.sqrt (W * (W - V)) - (W - V))
  rw [hroot, hvol]
  have hsq := Real.sq_sqrt (mul_pos hH hs).le
  have he : (2 * Real.pi * (Real.sqrt (H * s) / (s + 1))) ^ 2 =
      4 * Real.pi ^ 2 * H * s / (s + 1) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, hsq]
    ring
  rw [he, hdef, show 1 / t - 1 + 1 = 1 / t by ring]
  dsimp [W, coneVolume]
  field_simp [ht0.ne']
  ring

lemma areaIntegral_nonneg (g : ℝ → ℝ) : 0 ≤ areaIntegral g := by
  unfold areaIntegral
  apply intervalIntegral.integral_nonneg zero_le_one
  intro r _
  exact Real.sqrt_nonneg _

/-- The literal variational maximum, for every volume ratio strictly between zero and one. -/
theorem radial_cap_sharp (H V : ℝ) (hH : 0 < H) (hV : 0 < V) (hlt : V < coneVolume H) :
    IsGreatest {a : ℝ | ∃ g : ℝ → ℝ, Admissible H g ∧ capVolume g = V ∧ a = capArea g ^ 2}
      (sharpSquared (coneVolume H) V) := by
  let s := capParameter H V
  have hs : 0 < s := capParameter_pos hH hV hlt
  have hm := capVolume_profile_match hH hV hlt
  have hv := sharp_value_profile hH hV hlt
  refine ⟨⟨profile H s, profile_admissible hH.le hs, hm, hv.symm⟩, ?_⟩
  rintro a ⟨g, hg, hvol, rfl⟩
  have hm' : volumeIntegral g = volumeIntegral (profile H s) := by
    unfold capVolume at hvol hm
    have hp := Real.pi_pos
    exact mul_left_cancel₀ hp.ne' (hvol.trans hm.symm)
  have ho := matched_volume_optimal hH hs hg hm'
  rw [← hv]
  have ha : 0 ≤ capArea g := by
    unfold capArea
    exact mul_nonneg (by positivity) (areaIntegral_nonneg g)
  have hab : capArea g ≤ capArea (profile H s) := by
    unfold capArea
    exact mul_le_mul_of_nonneg_left ho (by positivity)
  exact pow_le_pow_left₀ ha hab 2

end FejesCap
