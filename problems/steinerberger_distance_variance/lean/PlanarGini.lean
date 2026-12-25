module

public import problems.steinerberger_distance_variance.lean.ScalarGini
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open MeasureTheory Set Real Function
namespace DistanceVariance.PlanarGini

def projection (θ : ℝ) (z : ℂ) := cos θ*z.re+sin θ*z.im
private def Ω := Ioc (-π/2) (π/2)
private def angles : Measure ℝ := volume.restrict Ω

private lemma half_le : -π/2 ≤ π/2 := by linarith [Real.pi_pos]
private instance : IsFiniteMeasure angles := ⟨by simp [angles,Ω]⟩

private lemma proj_polar (θ : ℝ) (z : ℂ) : projection θ z = ‖z‖*cos (θ-z.arg) := by
  rw [projection,Real.cos_sub,← Complex.norm_mul_cos_arg z,← Complex.norm_mul_sin_arg z]; ring
private lemma proj_bound (θ : ℝ) (z : ℂ) : |projection θ z| ≤ ‖z‖ := by
  rw [proj_polar,abs_mul,abs_norm]; exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
private lemma proj_sub (θ : ℝ) (z w : ℂ) : projection θ (z-w) = projection θ z - projection θ w := by simp [projection]; ring

private lemma shift {F : ℝ→ℝ} (h : Periodic F π) (x : ℝ) :
    ∫ t in (-π/2)..(π/2), F (t-x) = ∫ t in (-π/2)..(π/2), F t := by
  rw [intervalIntegral.integral_comp_sub_right]
  convert h.intervalIntegral_add_eq (-π/2-x) (-π/2) using 1 <;> ring_nf

/-- The two exact directional projection averages used in the planar argument. -/
theorem angular_linear_moments (z : ℂ) :
    (∫ θ in Ioc (-π/2) (π/2), |projection θ z|) = 2*‖z‖ ∧
    (∫ θ in Ioc (-π/2) (π/2), (projection θ z)^2) = (π/2)*‖z‖^2 := by
  simp_rw [proj_polar,abs_mul,abs_norm,mul_pow,integral_const_mul]
  rw [←intervalIntegral.integral_of_le half_le,←intervalIntegral.integral_of_le half_le]
  have P1 : Periodic (fun t:ℝ=>|cos t|) π := fun t => by simp
  have P2 : Periodic (fun t:ℝ=>(cos t)^2) π := fun t => by simp
  rw [shift P1, shift P2]
  have hi : (∫ t in (-π/2)..(π/2), |cos t|) = ∫ t in (-π/2)..(π/2), cos t := by
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le half_le] at ht
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (by simpa [neg_div] using ht))
  rw [hi,integral_cos,integral_cos_sq]
  constructor <;> simp [neg_div] <;> ring

private lemma int_first (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z:ℂ=>‖z‖^2) μ) : Integrable (fun z:ℂ=>‖z‖) μ := by
  refine ((integrable_const (1:ℝ)).add h2).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  change ‖‖z‖‖ ≤ 1+‖z‖^2; rw [Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith only [sq_nonneg (‖z‖-1/2)]

private def h (μ : Measure ℂ) (t : ℝ) : ℝ := ∫ (p : ℂ × ℂ), |projection t (p.1-p.2)| ∂μ.prod μ
private def q (μ : Measure ℂ) (t : ℝ) : ℝ := ∫ (z : ℂ), (projection t z)^2 ∂μ

private lemma proj_gini (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z:ℂ=>‖z‖^2) μ) (t : ℝ) : 3*(h μ t)^2 ≤ 4*q μ t := by
  let ν := μ.map (projection t)
  have hm : Measurable (projection t) := by unfold projection; fun_prop
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Measure.map_apply hm]⟩
  have i1 : Integrable (fun x:ℝ=>x-0) ν := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr
    apply (int_first μ h2).mono' (by fun_prop [projection])
    exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using proj_bound t z
  have i2 : Integrable (fun x:ℝ=>(x-0)^2) ν := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr
    apply h2.mono' (by fun_prop [projection])
    exact ae_of_all _ fun z => by
      simpa only [Function.comp_apply,sub_zero,Real.norm_of_nonneg (sq_nonneg _)] using
        sq_le_sq' ((abs_le.mp (proj_bound t z)).1) ((abs_le.mp (proj_bound t z)).2)
  have H := ScalarGini.gini_sq_le ν 0 i1 i2
  simp only [sub_zero] at H
  dsimp only [ν] at H
  rw [Measure.map_prod_map _ _ hm hm,integral_map (by fun_prop) (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop)] at H
  simpa [h,q,proj_sub] using H

/-- The sharp planar mean-distance/second-moment bound for arbitrary probability laws on
ℝ², represented by ℂ. No geometric or angular moment hypotheses. -/
theorem planar_mean_sq_le (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z:ℂ=>‖z‖^2) μ) :
    (∫ (p : ℂ × ℂ), ‖p.1-p.2‖ ∂μ.prod μ)^2 ≤ π^2/6 * ∫ z, ‖z‖^2 ∂μ := by
  let ν := μ.prod μ
  let e := ∫ (p : ℂ × ℂ), ‖p.1-p.2‖ ∂ν
  let m := ∫ z, ‖z‖^2 ∂μ
  have idist : Integrable (fun p:ℂ × ℂ=>‖p.1-p.2‖) ν := by
    have H := int_first μ h2
    exact ((H.comp_fst μ).add (H.comp_snd μ)).mono' (by fun_prop)
      (ae_of_all _ fun p => by simpa using norm_sub_le p.1 p.2)
  have hnon (t:ℝ) : 0 ≤ h μ t := integral_nonneg (fun _=>abs_nonneg _)
  have iH : Integrable (fun z : (ℂ × ℂ) × ℝ => |projection z.2 (z.1.1-z.1.2)|) (ν.prod angles) := by
    refine (idist.comp_fst angles).mono' (by fun_prop [projection]) (ae_of_all _ fun z=>?_)
    simpa using proj_bound z.2 (z.1.1-z.1.2)
  have iQ : Integrable (fun z : ℂ × ℝ => (projection z.2 z.1)^2) (μ.prod angles) := by
    refine (h2.comp_fst angles).mono' (by fun_prop [projection]) (ae_of_all _ fun z=>?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      sq_le_sq' ((abs_le.mp (proj_bound z.2 z.1)).1) ((abs_le.mp (proj_bound z.2 z.1)).2)
  have H1 : ∫ t,h μ t ∂angles = 2*e := by
    have H := integral_integral_swap (μ:=ν) (ν:=angles) (f:=fun (z:ℂ × ℂ) t => |projection t (z.1-z.2)|) iH
    have Hp (z:ℂ × ℂ) : (∫ t, |projection t (z.1-z.2)| ∂angles)=2*‖z.1-z.2‖ := (angular_linear_moments _).1
    simp_rw [Hp] at H; rw [integral_const_mul] at H; exact H.symm
  have Q1 : ∫ t,q μ t ∂angles = (π/2)*m := by
    have H := integral_integral_swap (μ:=μ) (ν:=angles) (f:=fun (z:ℂ) t => (projection t z)^2) iQ
    have Hp (z:ℂ) : (∫ t, (projection t z)^2 ∂angles)=(π/2)*‖z‖^2 := (angular_linear_moments _).2
    simp_rw [Hp] at H; rw [integral_const_mul] at H; exact H.symm
  have ih : Integrable (h μ) angles := iH.integral_prod_right
  have iq : Integrable (q μ) angles := iQ.integral_prod_right
  have ih2 : Integrable (fun t=>(h μ t)^2) angles := by
    apply (iq.const_mul 4).mono' (ih.aestronglyMeasurable.pow 2)
    exact ae_of_all _ fun t=>by change ‖(h μ t)^2‖ ≤ 4*q μ t; rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith only [proj_gini μ h2 t, sq_nonneg (h μ t)]
  have G := integral_mono (ih2.const_mul 3) (iq.const_mul 4) (proj_gini μ h2)
  change (∫ t, 3*(h μ t)^2 ∂angles) ≤ ∫ t, 4*q μ t ∂angles at G
  rw [integral_const_mul,integral_const_mul,Q1] at G
  have mass : angles.real univ=π := by
    simp [angles,Measure.real,Ω,Real.volume_Ioc,show 0 ≤ π/2 - -π/2 by linarith [Real.pi_pos]]; ring
  let c:=2*e/π
  have v := integral_nonneg (μ:=angles) (fun t=>sq_nonneg (h μ t-c))
  have heq : (fun t=>(h μ t-c)^2) = fun t=>(h μ t)^2-2*c*(h μ t)+c^2 := by funext t; ring
  rw [heq] at v
  have iD : Integrable (fun t=>(h μ t)^2-2*c*(h μ t)) angles := ih2.sub (ih.const_mul _)
  rw [integral_add iD (integrable_const _),integral_sub ih2 (ih.const_mul _),integral_const_mul,H1,integral_const,smul_eq_mul,mass] at v
  have hc : c*π=2*e := by dsimp [c]; field_simp
  have hπ := Real.pi_pos
  change e^2 ≤ π^2/6*m
  nlinarith only [mul_nonneg hπ.le (le_trans v le_rfl),mul_le_mul_of_nonneg_left G hπ.le,
    congrArg (fun z:ℝ=>z*e) hc,congrArg (fun z:ℝ=>z*c*π) hc]

#print axioms angular_linear_moments
#print axioms planar_mean_sq_le
end DistanceVariance.PlanarGini
