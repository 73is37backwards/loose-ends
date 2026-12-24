module

public import problems.reduced_body_max_area.lean.Cut

@[expose] public section

/-! From the definition of a reduced body to the normalized form used in the proof. -/

open Real Set MeasureTheory
open scoped RealInnerProductSpace ENNReal Pointwise

namespace ReducedBody

theorem width_smul {c : ℝ} (hc : 0 ≤ c) (K : Set Plane) (v : Plane) :
    width (c • K) v = c * width K v := by
  have e : (fun x => ⟪x, v⟫) '' (c • K) = c • ((fun x => ⟪x, v⟫) '' K) := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by simp [real_inner_smul_left]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by simp [real_inner_smul_left]⟩
  rw [width, width, e, Real.sSup_smul_of_nonneg hc, Real.sInf_smul_of_nonneg hc, smul_eq_mul,
    smul_eq_mul, mul_sub]

theorem thickness_smul {c : ℝ} (hc : 0 ≤ c) (K : Set Plane) :
    thickness (c • K) = c * thickness K := by
  rw [thickness, thickness, Real.mul_iInf_of_nonneg hc]
  simp only [width_smul hc]

theorem IsReduced.smul {K : Set Plane} (H : IsReduced K) {c : ℝ} (hc : 0 < c) : IsReduced (c • K) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  refine ⟨h1.smul c, h2.smul c, ?_, fun L hL hLc hLK hne => ?_⟩
  · rw [interior_smul₀ hc.ne']; exact h3.smul_set
  · have h5 : L = c • (c⁻¹ • L) := by rw [smul_inv_smul₀ hc.ne']
    have h6 := h4 (c⁻¹ • L) (hL.smul _) (hLc.smul _)
      (by rw [← inv_smul_smul₀ hc.ne' K]; exact smul_set_mono hLK)
      (fun h => hne (by rw [h5, h]))
    rw [h5, thickness_smul hc.le, thickness_smul hc.le]
    exact mul_lt_mul_of_pos_left h6 hc

theorem IsReduced.thickness_pos {K : Set Plane} (H : IsReduced K) : 0 < thickness K := by
  obtain ⟨h1, -, h3, -⟩ := H
  obtain ⟨x, hx⟩ := h3
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hne : K.Nonempty := ⟨x, interior_subset hx⟩
  refine lt_of_lt_of_le hρ (le_thickness h1 hne fun t => ?_)
  have key : ∀ s, ⟪x, u s⟫ + ρ / 2 ≤ h K s := by
    intro s
    have hm : x + (ρ / 2) • u s ∈ K := interior_subset (hb (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, Real.norm_eq_abs,
        abs_of_pos (by positivity)]; linarith))
    have := le_h h1 hm s
    rw [inner_add_left, real_inner_smul_left, u_inner, sub_self, cos_zero] at this
    linarith
  have a1 := key t; have a2 := key (t + π)
  rw [u_pi, inner_neg_right] at a2
  linarith

theorem IsReduced.red {K : Set Plane} (H : IsReduced K) (h : thickness K = 1) :
    Red K ∧ ∃ a, Unit1 K a := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hne : K.Nonempty := h3.mono interior_subset
  have h5 : ∀ t, 1 ≤ ReducedBody.h K t + ReducedBody.h K (t + π) := fun t => by
    rw [← h]; exact thickness_le h1 hne t
  refine ⟨⟨h1, h2, hne, h5, fun L hL hLc hLn hLK hne' => ?_⟩, ?_⟩
  · by_contra hn
    push Not at hn
    have := h4 L hL hLc hLK hne'
    rw [h] at this
    linarith [le_thickness hL hLn hn]
  · have hc := continuous_h h1 hne
    set f : ℝ → ℝ := fun t => ReducedBody.h K t + ReducedBody.h K (t + π) with hf
    have hfc : Continuous f := by fun_prop
    have hp : Function.Periodic f (2 * π) := by
      intro t
      simp only [hf]
      rw [h_two_pi, show t + 2 * π + π = t + π + 2 * π by ring, h_two_pi]
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
      ⟨0, le_rfl, by positivity⟩ hfc.continuousOn
    refine ⟨a, le_antisymm ?_ (h5 a)⟩
    rw [← h]
    refine le_thickness h1 hne fun t => ?_
    obtain ⟨t', ht', e⟩ := hp.exists_mem_Ico₀ two_pi_pos t
    show f a ≤ f t
    rw [e]
    exact ha ⟨ht'.1, ht'.2.le⟩

end ReducedBody
