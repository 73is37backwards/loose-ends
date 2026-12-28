module
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal NNReal

namespace HardyProfile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def profile (n p : ℝ) (d r : E → ℝ) (x : E) : ℝ :=
  Real.exp ((2 / p) * Real.log (d x) + ((4 - n) / p) * Real.log (r x) -
    (4 / p) * Real.log (r x + d x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem profile_pos (n p : ℝ) (d r : E → ℝ) (x : E) :
    0 < profile n p d r x := Real.exp_pos _

theorem profile_derivative (n p : ℝ) (d r : E → ℝ) (x : E)
    {D R : E →L[ℝ] ℝ} (hd : HasFDerivAt d D x) (hr : HasFDerivAt r R x)
    (hdpos : 0 < d x) (hrpos : 0 < r x) :
    HasFDerivAt (profile n p d r)
      (profile n p d r x •
        (((2 / p) * (d x)⁻¹ - (4 / p) * (r x + d x)⁻¹) • D +
         (((4 - n) / p) * (r x)⁻¹ - (4 / p) * (r x + d x)⁻¹) • R)) x := by
  have hsum : 0 < r x + d x := add_pos hrpos hdpos
  have h := (((hd.log hdpos.ne').const_mul (2 / p)).add
    ((hr.log hrpos.ne').const_mul ((4 - n) / p))).sub
      (((hr.add hd).log hsum.ne').const_mul (4 / p))
  convert h.exp using 1
  · rfl
  · ext v
    simp [profile, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring

theorem coefficient_bound (n d r : ℝ) (hn : 4 ≤ n) (hd : 0 < d)
    (hr : 0 < r) (hdr : d ≤ r) :
    let a := 2 - 4 * d / (r + d)
    let b := (n - 4) * d / r + 4 * d / (r + d)
    0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ n - 2 := by
  dsimp
  have hsum : 0 < r + d := add_pos hr hd
  refine ⟨?_, ?_, ?_⟩
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hsum).mpr
    linarith
  · positivity
  · have hb : (n - 4) * d / r ≤ n - 4 := by
      apply (div_le_iff₀ hr).mpr
      exact mul_le_mul_of_nonneg_left hdr (by linarith)
    linarith

theorem profile_fderiv_bound (n p : ℝ) (d r : E → ℝ) (x : E)
    (hn : 4 ≤ n) (hp : 0 < p) (hdpos : 0 < d x) (hrpos : 0 < r x)
    (hdr : d x ≤ r x) (hd : DifferentiableAt ℝ d x)
    (hr : DifferentiableAt ℝ r x)
    (hD : ‖fderiv ℝ d x‖ ≤ 1) (hR : ‖fderiv ℝ r x‖ ≤ 1) :
    p * d x * ‖fderiv ℝ (profile n p d r) x‖ ≤ (n - 2) * profile n p d r x := by
  let D := fderiv ℝ d x
  let R := fderiv ℝ r x
  let a := 2 - 4 * d x / (r x + d x)
  let b := (n - 4) * d x / r x + 4 * d x / (r x + d x)
  have hc : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ n - 2 :=
    coefficient_bound n (d x) (r x) hn hdpos hrpos hdr
  have hu : 0 < profile n p d r x := profile_pos _ _ _ _ _
  have hscale : 0 < p * d x := mul_pos hp hdpos
  have hs : 0 < r x + d x := add_pos hrpos hdpos
  have hca : (p * d x) * ((2 / p) * (d x)⁻¹ - (4 / p) * (r x + d x)⁻¹) = a := by
    dsimp [a]
    field_simp
  have hcb : (p * d x) * (((4 - n) / p) * (r x)⁻¹ - (4 / p) * (r x + d x)⁻¹) = -b := by
    dsimp [b]
    field_simp
    ring
  have hf := (profile_derivative n p d r x hd.hasFDerivAt hr.hasFDerivAt hdpos hrpos).fderiv
  have hsmap : (p * d x) • fderiv ℝ (profile n p d r) x =
      profile n p d r x • (a • D + (-b) • R) := by
    rw [hf]
    simp only [smul_smul, smul_add]
    simp only [← mul_assoc]
    change (p * d x * profile n p d r x *
        ((2 / p) * (d x)⁻¹ - (4 / p) * (r x + d x)⁻¹)) • D +
        (p * d x * profile n p d r x *
        (((4 - n) / p) * (r x)⁻¹ - (4 / p) * (r x + d x)⁻¹)) • R = _
    rw [show p * d x * profile n p d r x *
        ((2 / p) * (d x)⁻¹ - (4 / p) * (r x + d x)⁻¹) =
        profile n p d r x * a by rw [← hca]; ring]
    rw [show p * d x * profile n p d r x *
        (((4 - n) / p) * (r x)⁻¹ - (4 / p) * (r x + d x)⁻¹) =
        profile n p d r x * (-b) by rw [← hcb]; ring]
  have hnorm : ‖a • D + (-b) • R‖ ≤ n - 2 := calc
    ‖a • D + (-b) • R‖ ≤ ‖a • D‖ + ‖(-b) • R‖ := norm_add_le _ _
    _ = a * ‖D‖ + b * ‖R‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1, abs_of_nonneg hc.2.1]
    _ ≤ a * 1 + b * 1 := add_le_add
      (mul_le_mul_of_nonneg_left hD hc.1) (mul_le_mul_of_nonneg_left hR hc.2.1)
    _ ≤ n - 2 := by simpa using hc.2.2
  calc
    p * d x * ‖fderiv ℝ (profile n p d r) x‖ =
        ‖(p * d x) • fderiv ℝ (profile n p d r) x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
    _ = ‖profile n p d r x • (a • D + (-b) • R)‖ := congrArg norm hsmap
    _ = profile n p d r x * ‖a • D + (-b) • R‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
    _ ≤ (n - 2) * profile n p d r x := by
      rw [mul_comm (n - 2)]
      exact mul_le_mul_of_nonneg_left hnorm hu.le

theorem profile_mass (n p d r : ℝ) (hp : 0 < p) (hd : 0 < d) (hr : 0 < r) :
    ((Real.exp ((2 / p) * Real.log d + ((4 - n) / p) * Real.log r -
      (4 / p) * Real.log (r + d))) ^ p) =
      d ^ (2 : ℝ) * r ^ (4 - n) / (r + d) ^ (4 : ℝ) := by
  rw [← Real.exp_mul]
  have he : ((2 / p) * Real.log d + ((4 - n) / p) * Real.log r -
      (4 / p) * Real.log (r + d)) * p =
      Real.log d * 2 + Real.log r * (4 - n) - Real.log (r + d) * 4 := by
    field_simp
  rw [he, Real.exp_sub, Real.exp_add, Real.exp_mul, Real.exp_log hd, Real.exp_mul,
    Real.exp_log hr, Real.exp_mul, Real.exp_log (add_pos hr hd)]

theorem weighted_pointwise (p K d u g : ℝ)
    (hp : 0 < p) (hK : 0 ≤ K) (hd : 0 < d) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (h : d * g ≤ K * u) :
    d ^ (p - 2) * g ^ p ≤ K ^ p * (d ^ (-2 : ℝ) * u ^ p) := by
  have hh := Real.rpow_le_rpow (mul_nonneg hd.le hg) h hp.le
  rw [Real.mul_rpow hd.le hg, Real.mul_rpow hK hu] at hh
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hd.le (-2))
  rw [← mul_assoc, ← Real.rpow_add hd, show (-2 : ℝ) + p = p - 2 by ring] at hm
  calc
    d ^ (p - 2) * g ^ p ≤ d ^ (-2 : ℝ) * (K ^ p * u ^ p) := hm
    _ = _ := by ring

theorem profile_mass_bound (n p d r : ℝ) (hp : 0 < p) (hd : 0 < d)
    (hr : 0 < r) :
    d ^ (-2 : ℝ) *
      (Real.exp ((2 / p) * Real.log d + ((4 - n) / p) * Real.log r -
        (4 / p) * Real.log (r + d))) ^ p ≤ r ^ (-n) := by
  rw [profile_mass n p d r hp hd hr]
  have hsum : 0 < r + d := add_pos hr hd
  have hexp : r ^ (4 - n) = r ^ (-n) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hpow : r ^ (4 : ℝ) ≤ (r + d) ^ (4 : ℝ) :=
    Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
  rw [hexp]
  have hdprod : d ^ (-2 : ℝ) * d ^ (2 : ℝ) = 1 := by
    rw [← Real.rpow_add hd]
    norm_num
  rw [mul_div_assoc, ← mul_assoc (d ^ (-2 : ℝ)),
      hdprod, one_mul]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hsum (4 : ℝ))).mpr
  exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le (-n))

section Domain
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem distance_profile_ae (n p : ℝ) (F : Set E) (y : E)
    (hF : IsClosed F) (hy : y ∈ F) (hn : 4 ≤ n) (hp : 0 < p) :
    ∀ᵐ x ∂μ, x ∉ F →
      p * Metric.infDist x F *
        ‖fderiv ℝ (profile n p (fun z => Metric.infDist z F)
          (fun z => Metric.infDist z {y})) x‖ ≤
      (n - 2) * profile n p (fun z => Metric.infDist z F)
        (fun z => Metric.infDist z {y}) x := by
  let d := fun z : E => Metric.infDist z F
  let r := fun z : E => Metric.infDist z {y}
  have hd : LipschitzWith 1 d := Metric.lipschitz_infDist_pt F
  have hr : LipschitzWith 1 r := Metric.lipschitz_infDist_pt {y}
  filter_upwards [hd.ae_differentiableAt_of_real (μ := μ),
    hr.ae_differentiableAt_of_real (μ := μ)] with x hdif hrif hx
  have hdpos : 0 < d x := (hF.notMem_iff_infDist_pos ⟨y, hy⟩).mp hx
  have hdr : d x ≤ r x := by
    dsimp [d, r]
    rw [Metric.infDist_singleton]
    exact Metric.infDist_le_dist_of_mem hy
  have hrpos : 0 < r x := hdpos.trans_le hdr
  have hD : ‖fderiv ℝ d x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hd
  have hR : ‖fderiv ℝ r x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hr
  exact profile_fderiv_bound n p d r x hn hp hdpos hrpos hdr hdif hrif hD hR
theorem distance_profile_weighted_ae (n p : ℝ) (F : Set E) (y : E)
    (hF : IsClosed F) (hy : y ∈ F) (hn : 4 ≤ n) (hp : 0 < p) :
    ∀ᵐ x ∂μ, x ∉ F →
      (Metric.infDist x F) ^ (p - 2) *
        ‖fderiv ℝ (profile n p (fun z => Metric.infDist z F)
          (fun z => Metric.infDist z {y})) x‖ ^ p ≤
      ((n - 2) / p) ^ p * ((Metric.infDist x F) ^ (-2 : ℝ) *
        (profile n p (fun z => Metric.infDist z F)
          (fun z => Metric.infDist z {y}) x) ^ p) := by
  filter_upwards [distance_profile_ae μ n p F y hF hy hn hp] with x hx hnot
  have hd := (hF.notMem_iff_infDist_pos ⟨y, hy⟩).mp hnot
  have h := hx hnot
  have hK : 0 ≤ (n - 2) / p := div_nonneg (by linarith) hp.le
  apply weighted_pointwise p ((n-2)/p) _ _ _ hp hK hd
    (profile_pos _ _ _ _ _).le (norm_nonneg _)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h
end Domain
end HardyProfile
#print axioms HardyProfile.profile_fderiv_bound
#print axioms HardyProfile.profile_mass
#print axioms HardyProfile.distance_profile_ae
#print axioms HardyProfile.profile_mass_bound
#print axioms HardyProfile.distance_profile_weighted_ae

end AvkhadievHardyProblem8
