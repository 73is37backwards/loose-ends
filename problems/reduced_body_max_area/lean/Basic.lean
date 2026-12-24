module

public import Mathlib

@[expose] public section

open Real Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace ReducedBody

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Width of `K` in the direction `v`. -/
noncomputable def width (K : Set Plane) (v : Plane) : ℝ :=
  sSup ((fun x => ⟪x, v⟫) '' K) - sInf ((fun x => ⟪x, v⟫) '' K)

/-- Thickness (minimal width) of `K`. -/
noncomputable def thickness (K : Set Plane) : ℝ :=
  ⨅ v : Metric.sphere (0 : Plane) 1, width K v

/-- A convex body is reduced if every strictly smaller compact convex set has smaller thickness. -/
def IsReduced (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    ∀ L : Set Plane, IsCompact L → Convex ℝ L → L ⊆ K → L ≠ K → thickness L < thickness K

/-- Unit vector at angle `t`. -/
noncomputable def u (t : ℝ) : Plane := !₂[cos t, sin t]

/-- Support function in the direction `u t`. -/
noncomputable def h (K : Set Plane) (t : ℝ) : ℝ := sSup ((fun x => ⟪x, u t⟫) '' K)

theorem inner_eq (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem inner_u (x : Plane) (t : ℝ) : ⟪x, u t⟫ = x 0 * cos t + x 1 * sin t := by
  rw [inner_eq]; simp [u]

theorem norm_u (t : ℝ) : ‖u t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [u, Fin.sum_univ_two]

theorem u_pi (t : ℝ) : u (t + π) = -u t := by
  ext i; fin_cases i <;> simp [u, cos_add_pi, sin_add_pi]

theorem u_inner (s t : ℝ) : ⟪u s, u t⟫ = cos (s - t) := by
  rw [inner_u, cos_sub]; simp [u]

theorem exists_u {v : Plane} (hv : ‖v‖ = 1) : ∃ t, v = u t := by
  have h1 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq v
    rw [hv, Fin.sum_univ_two] at this
    have h2 := congrArg (· ^ 2) this
    simp only [one_pow] at h2
    rw [sq_sqrt (by positivity)] at h2
    simpa using h2.symm
  obtain ⟨t, h2, h3⟩ : ∃ t, v 0 = cos t ∧ v 1 = sin t := by
    have hz : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h1, sqrt_one]
    refine ⟨Complex.arg ⟨v 0, v 1⟩, ?_, ?_⟩
    · have := Complex.norm_mul_cos_arg ⟨v 0, v 1⟩; rw [hz, one_mul] at this; exact this.symm
    · have := Complex.norm_mul_sin_arg ⟨v 0, v 1⟩; rw [hz, one_mul] at this; exact this.symm
  refine ⟨t, ?_⟩
  ext i; fin_cases i <;> simp [u, h2, h3]

section support
variable {K : Set Plane}

theorem bddAbove_inner (hK : IsCompact K) (v : Plane) : BddAbove ((fun x => ⟪x, v⟫) '' K) :=
  (hK.image (by fun_prop)).bddAbove

theorem le_h (hK : IsCompact K) {x : Plane} (hx : x ∈ K) (t : ℝ) : ⟪x, u t⟫ ≤ h K t :=
  le_csSup (bddAbove_inner hK _) ⟨x, hx, rfl⟩

theorem exists_h (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) : ∃ x ∈ K, ⟪x, u t⟫ = h K t := by
  obtain ⟨x, hx, he⟩ := (hK.image (f := fun x => ⟪x, u t⟫) (by fun_prop)).sSup_mem (hne.image _)
  exact ⟨x, hx, he⟩

theorem width_u (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    width K (u t) = h K t + h K (t + π) := by
  obtain ⟨x, hx, he⟩ := exists_h hK hne (t + π)
  have : sInf ((fun x => ⟪x, u t⟫) '' K) = - h K (t + π) := by
    apply le_antisymm
    · refine csInf_le (hK.image (by fun_prop)).bddBelow ⟨x, hx, ?_⟩
      rw [← he, u_pi, inner_neg_right]; simp
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have := le_h hK hy (t + π)
      rw [u_pi, inner_neg_right] at this; simp only; linarith
  rw [width, this]; simp only [h]; ring

theorem width_nonneg (hK : IsCompact K) (hne : K.Nonempty) (v : Plane) : 0 ≤ width K v := by
  obtain ⟨x, hx⟩ := hne
  have h1 := le_csSup (bddAbove_inner hK v) ⟨x, hx, rfl⟩
  have h2 := csInf_le (hK.image (f := fun x => ⟪x, v⟫) (by fun_prop)).bddBelow ⟨x, hx, rfl⟩
  unfold width; linarith

theorem thickness_le (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    thickness K ≤ h K t + h K (t + π) := by
  rw [← width_u hK hne]
  exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact width_nonneg hK hne _⟩
    (⟨u t, by simp [norm_u]⟩ : Metric.sphere (0 : Plane) 1)

theorem le_thickness (hK : IsCompact K) (hne : K.Nonempty) {c : ℝ}
    (hc : ∀ t, c ≤ h K t + h K (t + π)) : c ≤ thickness K := by
  have : Nonempty (Metric.sphere (0 : Plane) 1) := ⟨⟨u 0, by simp [norm_u]⟩⟩
  refine le_ciInf ?_
  rintro ⟨v, hv⟩
  obtain ⟨t, rfl⟩ := exists_u (by simpa using hv)
  simp only [width_u hK hne]; exact hc t

/-- If all widths are at least `1`, then every unit vector is a difference of points of `K`. -/
theorem exists_chord (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    (hw : ∀ t, 1 ≤ h K t + h K (t + π)) (t : ℝ) : ∃ p ∈ K, ∃ q ∈ K, p - q = u t := by
  by_contra hcon
  have hD : u t ∉ K - K := by
    rintro ⟨p, hp, q, hq, he⟩; exact hcon ⟨p, hp, q, hq, he⟩
  obtain ⟨f, c, hf, hfc⟩ := geometric_hahn_banach_closed_point (hc.sub hc) (by rw [sub_eq_add_neg]; exact (hK.add hK.neg).isClosed) hD
  obtain ⟨v, hv⟩ : ∃ v : Plane, ∀ x, f x = ⟪v, x⟫ :=
    ⟨(InnerProductSpace.toDual ℝ Plane).symm f, fun x => by simp⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hne
    have h1 := hf (x - x) ⟨x, hx, x, hx, rfl⟩
    rw [hv] at h1 hfc; simp at h1 hfc; linarith
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨s, hs⟩ := exists_u (v := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm]; field_simp)
  have hvs : v = ‖v‖ • u s := by rw [← hs, smul_smul]; field_simp; simp
  obtain ⟨x, hx, hxe⟩ := exists_h hK hne s
  obtain ⟨y, hy, hye⟩ := exists_h hK hne (s + π)
  have h1 := hf (x - y) ⟨x, hx, y, hy, rfl⟩
  rw [hv, hvs, real_inner_smul_left, real_inner_comm, inner_sub_left, hxe] at h1
  rw [u_pi, inner_neg_right] at hye
  have h2 := hw s
  rw [hv, hvs, real_inner_smul_left, u_inner] at hfc
  have h3 := cos_le_one (s - t)
  have h4 : ‖v‖ * 1 ≤ ‖v‖ * (h K s - ⟪y, u s⟫) := by gcongr; linarith
  have h5 : ‖v‖ * cos (s - t) ≤ ‖v‖ * 1 := by gcongr
  linarith

end support
end ReducedBody
