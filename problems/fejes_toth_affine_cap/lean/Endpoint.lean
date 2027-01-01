module

public import problems.fejes_toth_affine_cap.lean.Optimal
public import problems.fejes_toth_affine_cap.lean.GeometryWitness
public import problems.fejes_toth_affine_cap.lean.RadialSlope

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace FejesCap

/-- At the full cone volume, the nonsmooth calibration forces affine area zero.
This is the endpoint of the sharp formula, without a limiting shape assumption. -/
theorem full_volume_zero {H : ℝ} {g : ℝ → ℝ} (hH : 0 < H)
    (hg : Admissible H g) (hV : volumeIntegral g = H/3) :
    areaIntegral g = 0 := by
  apply le_antisymm _ (areaIntegral_nonneg g)
  by_contra! hA
  let A := areaIntegral g
  let T := 3*H/(4*A)+1
  let s := T^2/H
  have hA' : 0 < A := hA
  have hT : 0 < T := by dsimp [T]; positivity
  have hs : 0 < s := div_pos (sq_pos_of_pos hT) hH
  have hHs : H*s=T^2 := by dsimp [s]; field_simp [hH.ne']
  have hroot : Real.sqrt (H*s)=T := by rw [hHs,Real.sqrt_sq hT.le]
  have hTA : 4*T*A=3*H+4*A := by
    dsimp [T]
    field_simp [hA'.ne']
  have hlim : 2*(H*s)*(1/(s+1)) ≤ 2*H := by
    rw [show 2*(H*s)*(1/(s+1)) = (2*H*s)/(s+1) by ring]
    apply (div_le_iff₀ (by linarith : 0<s+1)).2
    nlinarith
  have h := integrated_majorant hH hs hg
  rw [hV, rootIntegral_eval hs, hroot, show areaIntegral g = A from rfl, hTA] at h
  nlinarith

theorem full_capVolume_zero {H : ℝ} {g : ℝ → ℝ} (hH : 0 < H)
    (hg : Admissible H g) (hV : capVolume g = coneVolume H) :
    capArea g = 0 := by
  have he : volumeIntegral g = H/3 := by
    unfold capVolume coneVolume at hV
    apply mul_left_cancel₀ Real.pi_pos.ne'
    calc
      _ = Real.pi*H/3 := hV
      _ = _ := by ring
  simp [capArea, full_volume_zero hH hg he]

def linearHeight (H r : ℝ) : ℝ := H*(1-r)

theorem linearHeight_radial {H : ℝ} (hH : 0 ≤ H) :
    RadialHeight H (linearHeight H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [linearHeight, smul_eq_mul]
    linarith [show H*(a+b)=H from by rw [hab]; ring]
  · intro r hr s hs hrs
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hrs 1) hH
  · intro r hr
    exact mul_nonneg hH (sub_nonneg.mpr hr.2)
  · intro r hr
    exact le_rfl

theorem linearHeight_continuous (H : ℝ) : Continuous (linearHeight H) := by
  unfold linearHeight
  fun_prop

theorem linearHeight_derivative (H r : ℝ) : HasDerivAt (linearHeight H) (-H) r := by
  convert ((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).const_mul H using 1
  · rfl
  · ring

theorem radialSlope_linear {H r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    radialSlope H (linearHeight H) r = H := by
  rw [radialSlope_eq_neg_deriv hr (linearHeight_derivative H r).differentiableAt,
    (linearHeight_derivative H r).deriv,neg_neg]

theorem areaIntegral_linear_zero (H : ℝ) :
    areaIntegral (radialSlope H (linearHeight H)) = 0 := by
  unfold areaIntegral
  calc
    _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro r hr
      have he : radialSlope H (linearHeight H) =ᶠ[𝓝 r] (fun _ ↦ H) := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
        exact radialSlope_linear ht
      unfold areaIntegrand
      rw [he.deriv_eq]
      simp
    _ = _ := by simp

theorem volumeIntegral_linear (H : ℝ) :
    volumeIntegral (radialSlope H (linearHeight H)) = H/3 := by
  unfold volumeIntegral
  calc
    _ = ∫ r in (0:ℝ)..1, H*r^2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro r hr
      change r^2 * radialSlope H (linearHeight H) r = H*r^2
      rw [radialSlope_linear hr]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring

/-- Literal full right circular cone as a convex cap pair. -/
def fullConePair (H : ℝ) (hH : 0 < H) : CapPair where
  E := baseDisk
  apex := ((0:Base),H)
  body := radialBody (linearHeight H)
  E_convex := baseDisk_convex
  E_compact := baseDisk_compact
  E_interior := baseDisk_interior
  apex_pos := hH
  body_convex := radialBody_convex (linearHeight_radial hH.le)
  body_compact := radialBody_compact hH.le (linearHeight_radial hH.le) (linearHeight_continuous H)
  body_interior := radialBody_interior (linearHeight_continuous H) (by simpa [linearHeight] using hH)
  base_in_body := radialBody_base_in (linearHeight_radial hH.le)
  body_in_cone := radialBody_cone_in hH (linearHeight_radial hH.le)

theorem fullConePair_body (H : ℝ) (hH : 0 < H) :
    (fullConePair H hH).body = cone baseDisk ((0:Base),H) := by
  change radialBody (linearHeight H) = cone baseDisk ((0:Base),H)
  rw [cone_eq_circular hH]
  ext p
  constructor
  · rintro ⟨hn,hz,hf⟩
    have he : p.2/H ≤ 1-‖p.1‖ := (div_le_iff₀ hH).2 (by simpa [linearHeight,mul_comm] using hf)
    exact ⟨hz, by linarith⟩
  · rintro ⟨hz,hn⟩
    have hd := div_nonneg hz hH.le
    have h' : p.2/H ≤ 1-‖p.1‖ := by linarith
    refine ⟨by linarith, hz, ?_⟩
    simpa [linearHeight,mul_comm] using (div_le_iff₀ hH).1 h'

theorem sharpSquared_self (W : ℝ) : sharpSquared W W = 0 := by
  simp [sharpSquared]

end FejesCap
