module

public import problems.fejes_toth_affine_cap.lean.GeometryWitness

@[expose] public section

noncomputable section

open Set Metric

namespace FejesCap

/-- A convex radial body containing the base and contained in the actual circular
cone automatically has a nonnegative concave, radially nonincreasing height
with the correct cone bound. Thus the symmetrization premise need not assume any
analytic properties of the slope or height. -/
theorem radialHeight_of_geometry {H : ℝ} (hH : 0 < H) (f : ℝ → ℝ)
    (hconv : Convex ℝ (radialBody f))
    (hbase : baseEmbed baseDisk ⊆ radialBody f)
    (hcone : radialBody f ⊆ cone baseDisk ((0:Base),H)) :
    RadialHeight H f := by
  let e : Base := EuclideanSpace.single (0:Fin 2) (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  have hnn : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ f r := by
    intro r hr
    have hx : r • e ∈ baseDisk := by simpa [baseDisk, mem_closedBall, dist_zero_right, hnorm r hr.1] using hr.2
    have hp : (r • e, (0:ℝ)) ∈ radialBody f := hbase ⟨r • e,hx,rfl⟩
    have hp' := hp.2.2
    change 0 ≤ f ‖r • e‖ at hp'
    rwa [hnorm r hr.1] at hp'
  have htop : ∀ r ∈ Icc (0:ℝ) 1, (r • e, f r) ∈ radialBody f := by
    intro r hr
    change ‖r • e‖ ≤ 1 ∧ 0 ≤ f r ∧ f r ≤ f ‖r • e‖
    rw [hnorm r hr.1]
    exact ⟨hr.2, hnn r hr, le_rfl⟩
  have hc : ∀ r ∈ Icc (0:ℝ) 1, f r ≤ H*(1-r) := by
    intro r hr
    have h := hcone (htop r hr)
    rw [cone_eq_circular hH] at h
    change 0 ≤ f r ∧ ‖r • e‖ ≤ 1-f r/H at h
    rw [hnorm r hr.1] at h
    have h' : f r/H ≤ 1-r := by linarith [h.2]
    have := (div_le_iff₀ hH).mp h'
    simpa [mul_comm] using this
  have hconc : ConcaveOn ℝ (Icc (0:ℝ) 1) f := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hconv (htop x hx) (htop y hy) ha hb hab
    have hh := h.2.2
    change a*f x + b*f y ≤ f ‖a • (x • e) + b • (y • e)‖ at hh
    rw [smul_smul, smul_smul, ← add_smul, hnorm _ (add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1))] at hh
    exact hh
  have hanti : AntitoneOn f (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    by_cases h : y=0
    · have h' : x=y := le_antisymm hxy (h ▸ hx.1)
      rw [h']
    have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm h)
    let a : ℝ := (1+x/y)/2
    let b : ℝ := (1-x/y)/2
    have hxyr : 0 ≤ x/y := div_nonneg hx.1 hy.1
    have hxyr' : x/y ≤ 1 := (div_le_iff₀ hypos).2 (by simpa using hxy)
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hab : a+b=1 := by dsimp [a,b]; ring
    have hnorm_neg : ‖(-y) • e‖ = y := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (neg_nonpos.mpr hy.1), neg_neg, he, mul_one]
    have hminus : ((-y) • e, f y) ∈ radialBody f := by
      change ‖(-y) • e‖ ≤ 1 ∧ 0 ≤ f y ∧ f y ≤ f ‖(-y) • e‖
      rw [hnorm_neg]
      exact ⟨hy.2, hnn y hy, le_rfl⟩
    have hcomb := hconv (htop y hy) hminus ha hb hab
    have hh := hcomb.2.2
    change a*f y + b*f y ≤ f ‖a • (y • e) + b • ((-y) • e)‖ at hh
    have heq : a*y+b*(-y)=x := by
      dsimp [a,b]
      field_simp [hypos.ne']
      ring
    have hz : a*f y+b*f y=f y := by linear_combination f y * hab
    rw [smul_smul, smul_smul, ← add_smul, heq, hnorm x hx.1, hz] at hh
    exact hh
  exact ⟨hconc,hanti,hnn,hc⟩

end FejesCap
