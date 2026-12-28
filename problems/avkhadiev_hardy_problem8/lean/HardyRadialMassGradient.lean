module
public import problems.avkhadiev_hardy_problem8.lean.HardyProfile
public import problems.avkhadiev_hardy_problem8.lean.HardyRadialCutoff
public import problems.avkhadiev_hardy_problem8.lean.HardyAnnulus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure Metric Set Filter Topology
namespace HardyRadialMassGradient
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def d {n : ℕ} (F : Set (E n)) (x : E n) : ℝ := Metric.infDist x F

def U {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) : E n → ℝ :=
  HardyProfile.profile n p (d F) (fun x => Metric.infDist x {y})

def radial {n : ℕ} (L : ℝ) (y : E n) (x : E n) : ℝ :=
  HardyRadialCutoff.chiRad L (dist x y)

def ann {n : ℕ} (L : ℝ) (y : E n) : Set (E n) :=
  HardyAnnulus.annulus y (Real.exp (-2*L)) (Real.exp (2*L))

/-- The nonzero logarithmic breakpoint lies on one of two null spheres. -/
theorem ae_log_radius_ne {n : ℕ} (y : E n) (b : ℝ) (hb : 0 < b) :
    ∀ᵐ x : E n ∂volume, 0 < dist x y → |Real.log (dist x y)| ≠ b := by
  have h₁ : ∀ᵐ x : E n ∂volume, x ∉ sphere y (Real.exp b) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere_of_ne_zero (volume : Measure (E n)) y (Real.exp_pos b).ne'
  have h₂ : ∀ᵐ x : E n ∂volume, x ∉ sphere y (Real.exp (-b)) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere_of_ne_zero (volume : Measure (E n)) y (Real.exp_pos (-b)).ne'
  filter_upwards [h₁,h₂] with x hx₁ hx₂ hr heq
  rcases (abs_eq hb.le).mp heq with heq | heq
  · apply hx₁
    rw [mem_sphere, ← Real.exp_log hr, heq]
  · apply hx₂
    rw [mem_sphere, ← Real.exp_log hr, heq]

/-- On the exterior of the radial annulus the cutoff is locally constant zero,
including at the pole. -/
theorem radial_hasFDerivAt_zero {n : ℕ} (L : ℝ) (hL : 0 < L) (y x : E n)
    (hx : x ∉ ann L y) : HasFDerivAt (radial L y) (0 : E n →L[ℝ] ℝ) x := by
  change ¬ (Real.exp (-2*L) ≤ dist y x ∧ dist y x ≤ Real.exp (2*L)) at hx
  rw [dist_comm y x, not_and_or, not_le, not_le] at hx
  have hr : ContinuousAt (fun z : E n => dist z y) x := (continuous_id.dist continuous_const).continuousAt
  have he : radial L y =ᶠ[𝓝 x] (fun _ : E n => (0:ℝ)) := by
    rcases hx with hsmall | hlarge
    · filter_upwards [hr.eventually (gt_mem_nhds hsmall)] with z hz
      exact HardyRadialCutoff.chiRad_zero_small hL (by simpa only [neg_mul] using hz.le)
    · filter_upwards [hr.eventually (lt_mem_nhds hlarge)] with z hz
      exact HardyRadialCutoff.chiRad_zero_large hL hz.le
  exact (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq he

/-- Actual cutoff differential bound for all points of positive radius off the
four null break spheres. Outside the annulus the derivative is zero. -/
theorem radial_gradient_pointwise {n : ℕ} (L : ℝ) (hL : 0 < L) (y x : E n)
    (hr : 0 < dist x y) (h₁ : |Real.log (dist x y)| ≠ L)
    (h₂ : |Real.log (dist x y)| ≠ 2*L)
    (hrad : DifferentiableAt ℝ (fun z : E n => dist z y) x) :
    DifferentiableAt ℝ (radial L y) x ∧
      ‖fderiv ℝ (radial L y) x‖ ≤ (ann L y).indicator (fun z => 1/(L*dist z y)) x := by
  classical
  by_cases hx : x ∈ ann L y
  · have hlip : LipschitzWith 1 (fun z : E n => dist z y) := by
      simpa only [Metric.infDist_singleton] using (Metric.lipschitz_infDist_pt ({y} : Set (E n)))
    have hb : ‖fderiv ℝ (fun z : E n => dist z y) x‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
    obtain ⟨D,hD,hDb⟩ := HardyRadialCutoff.chiRad_fderiv_bound hL (fun z : E n => dist z y) x _ hrad.hasFDerivAt hb hr h₁ h₂
    change HasFDerivAt (radial L y) D x at hD
    refine ⟨hD.differentiableAt,?_⟩
    rw [hD.fderiv, indicator_of_mem hx]
    exact hDb
  · have hD := radial_hasFDerivAt_zero L hL y x hx
    exact ⟨hD.differentiableAt, by rw [hD.fderiv, norm_zero, indicator_of_notMem hx]⟩

/-- Full a.e. gradient split for the actual untruncated profile with radial
cutoff. The profile derivative term is retained with the sharp coefficient,
and the cutoff derivative term is supported on the annulus. -/
theorem radial_product_gradient_ae {n : ℕ} (hn : 4 ≤ n) (p : ℝ) (hp : 0 < p)
    (F : Set (E n)) (hF : IsClosed F) (y : E n) (hy : y ∈ F)
    (L : ℝ) (hL : 0 < L) :
    ∀ᵐ x : E n ∂volume, x ∉ F →
      d F x * ‖fderiv ℝ (fun z => radial L y z * U p F y z) x‖ ≤
      ((n:ℝ)-2)/p * radial L y x * U p F y x +
        (ann L y).indicator (fun z => (1/L)*U p F y z) x := by
  classical
  have hd : LipschitzWith 1 (d F) := Metric.lipschitz_infDist_pt F
  have hr : LipschitzWith 1 (fun z : E n => Metric.infDist z {y}) := Metric.lipschitz_infDist_pt {y}
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  filter_upwards [hd.ae_differentiableAt_of_real (μ := (volume : Measure (E n))),
    hr.ae_differentiableAt_of_real (μ := (volume : Measure (E n))),
    ae_log_radius_ne y L hL, ae_log_radius_ne y (2*L) (by linarith),
    HardyProfile.distance_profile_ae (volume : Measure (E n)) n p F y hF hy hn' hp]
    with x hdx hrx hb₁ hb₂ hprof hx
  have hdpos : 0 < d F x := (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx
  have hdr : d F x ≤ dist x y := Metric.infDist_le_dist_of_mem hy
  have hrpos : 0 < dist x y := hdpos.trans_le hdr
  have hrpos' : 0 < Metric.infDist x {y} := by simpa [Metric.infDist_singleton] using hrpos
  have hradiff : DifferentiableAt ℝ (fun z : E n => dist z y) x := by simpa [Metric.infDist_singleton] using hrx
  have huDiff : DifferentiableAt ℝ (U p F y) x :=
    (HardyProfile.profile_derivative n p (d F) (fun z => Metric.infDist z {y}) x
      hdx.hasFDerivAt hrx.hasFDerivAt hdpos hrpos').differentiableAt
  have hUpos : 0 < U p F y x := HardyProfile.profile_pos _ _ _ _ _
  have hrad := radial_gradient_pointwise L hL y x hrpos (hb₁ hrpos) (hb₂ hrpos) hradiff
  have hcut : 0 ≤ radial L y x := HardyRadialCutoff.chiRad_nonneg _ _
  have huBound : d F x * ‖fderiv ℝ (U p F y) x‖ ≤ ((n:ℝ)-2)/p * U p F y x := by
    have h := hprof hx
    change p * d F x * ‖fderiv ℝ (U p F y) x‖ ≤ ((n:ℝ)-2) * U p F y x at h
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).2
    convert h using 1; ring
  have hradBound : d F x * ‖fderiv ℝ (radial L y) x‖ * U p F y x ≤
      (ann L y).indicator (fun z => (1/L)*U p F y z) x := by
    by_cases hmem : x ∈ ann L y
    · have h := hrad.2
      rw [indicator_of_mem hmem] at h ⊢
      have hscale : d F x * (1/(L*dist x y)) ≤ 1/L := by
        apply (le_div_iff₀ hL).2
        field_simp
        exact hdr
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h hdpos.le).trans hscale) hUpos.le
    · have h := hrad.2
      rw [indicator_of_notMem hmem] at h ⊢
      rw [le_antisymm h (norm_nonneg _), mul_zero, zero_mul]
  have hproduct := (hrad.1.hasFDerivAt.mul huDiff.hasFDerivAt).fderiv
  change d F x * ‖fderiv ℝ (radial L y * U p F y) x‖ ≤ _
  rw [hproduct]
  calc
    d F x * ‖radial L y x • fderiv ℝ (U p F y) x + U p F y x • fderiv ℝ (radial L y) x‖ ≤
      d F x * (‖radial L y x • fderiv ℝ (U p F y) x‖ + ‖U p F y x • fderiv ℝ (radial L y) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hdpos.le
    _ = radial L y x * (d F x * ‖fderiv ℝ (U p F y) x‖) +
         d F x * ‖fderiv ℝ (radial L y) x‖ * U p F y x := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcut, abs_of_nonneg hUpos.le]
      ring
    _ ≤ _ := by
      convert add_le_add (mul_le_mul_of_nonneg_left huBound hcut) hradBound using 1; ring

#print axioms ae_log_radius_ne
#print axioms radial_hasFDerivAt_zero
#print axioms radial_gradient_pointwise
#print axioms radial_product_gradient_ae
end
end HardyRadialMassGradient

end AvkhadievHardyProblem8
