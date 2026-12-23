module

public import problems.maximal_kernel_instability.lean.TwoWallIntegral
public import problems.maximal_kernel_instability.lean.AverageLimits
public import Mathlib.Tactic

@[expose] public section

set_option warningAsError true
open MeasureTheory Set
open scoped ENNReal
namespace KernelInstability.TwoWall
open KernelInstability
noncomputable section

def U (s y : ℝ) : ℝ := if |y| ≤ s then 1/(2*s) else 0
def K (y : ℝ) : ℝ := (23/24)*U 1 y + (1/24)*U 2 y
def MK (H f : ℝ → ℝ) (x : ℝ) := sSup (Avg H (fun t => |f t|) x '' Ioi 0)

theorem U_indicator (s : ℝ) :
    U s = (Icc (-s) s).indicator (fun _ => 1/(2*s)) := by
  ext x; simp [U,Set.indicator,abs_le]
theorem U_integrable (s : ℝ) : Integrable (U s) := by
  rw [U_indicator]; exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
theorem U_mass (s : ℝ) (hs : 0 < s) : (∫ y, U s y) = 1 := by
  rw [U_indicator,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le (by linarith)]
  simp only [smul_eq_mul]; field_simp; ring
theorem U_even (s x : ℝ) : U s (-x) = U s x := by simp [U]
theorem U_decreasing (s : ℝ) (hs : 0 < s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    U s b ≤ U s a := by
  unfold U; rw [abs_of_nonneg ha,abs_of_nonneg (ha.trans hab)]; split_ifs <;> first | positivity | linarith
theorem K_qualifies : Integrable K ∧ (∫ y, K y) = 1 ∧ (∀ y, 0 ≤ K y) ∧
    (∀ y, K (-y) = K y) ∧ AntitoneOn K (Ici 0) := by
  have i1 := (U_integrable 1).const_mul ((23:ℝ)/24)
  have i2 := (U_integrable 2).const_mul ((1:ℝ)/24)
  refine ⟨i1.add i2,?_,?_,?_,?_⟩
  · unfold K; rw [integral_add i1 i2,integral_const_mul,integral_const_mul,U_mass 1 (by norm_num),U_mass 2 (by norm_num)]; norm_num
  · intro y; unfold K U; split_ifs <;> norm_num
  · intro y; simp only [K,U_even]
  · intro a ha b _ hab; unfold K
    linarith [U_decreasing 1 (by norm_num) ha hab,U_decreasing 2 (by norm_num) ha hab]

theorem U_average (s x r : ℝ) (hs : 0 < s) (hr : 0 < r) (f : ℝ → ℝ) :
    Avg (U s) f x r = (∫ t in (x-s*r)..(x+s*r), f t)/(2*(s*r)) := by
  unfold Avg
  have h : (fun y => U s y * f (x-r*y)) =
      (Icc (-s) s).indicator (fun y => (1/(2*s))*f (x-r*y)) := by
    funext y; rw [U_indicator]; by_cases yy : y ∈ Icc (-s) s <;> simp [yy]
  rw [h,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -s≤s),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul f hr.ne' x]
  rw [show x-r*s = x-s*r by ring, show x-r*(-s) = x+s*r by ring]
  simp only [smul_eq_mul]; field_simp

theorem K_average (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hm : ∀ t, ‖f t‖ ≤ M)
    (x r : ℝ) (hr : 0 < r) :
    Avg K f x r = (23/24)*((∫ t in (x-r)..(x+r), f t)/(2*r))+
      (1/24)*((∫ t in (x-2*r)..(x+2*r), f t)/(2*(2*r))) := by
  have hh : Measurable (fun y : ℝ => x-r*y) := (show Continuous _ by fun_prop).measurable
  have hi (s : ℝ) : Integrable (fun y => U s y * f (x-r*y)) :=
    (U_integrable s).mul_bdd (hf.comp hh).aestronglyMeasurable (Filter.Eventually.of_forall (fun _ => hm _))
  have h : Avg K f x r = (23/24)*Avg (U 1) f x r + (1/24)*Avg (U 2) f x r := by
    unfold Avg K; simp only [add_mul,mul_assoc]
    rw [integral_add ((hi 1).const_mul _) ((hi 2).const_mul _),integral_const_mul,integral_const_mul]
  rw [h,U_average 1 x r (by norm_num) hr,U_average 2 x r (by norm_num) hr]; simp

theorem input_measurable : Measurable input := by
  have h (c : ℝ) : Measurable (heav c) := (heav_monotone c).measurable
  unfold input; exact (((h (-13)).sub (measurable_const.mul (h (-12)))).add (measurable_const.mul (h 12))).sub (h 13)
theorem input_le_one (t : ℝ) : input t ≤ 1 := by
  unfold input heav; split_ifs <;> norm_num; linarith
theorem K_maximal_input : MK K input = intervalMax input := by
  ext x; unfold MK intervalMax; congr 1; apply Set.image_congr
  intro r hr
  simp only [abs_of_nonneg (input_nonneg _)]
  apply K_average _ input_measurable 1 _ _ _ hr
  intro t; simpa [Real.norm_eq_abs,abs_of_nonneg (input_nonneg t)] using input_le_one t

/-- All the counterexample's kernel hypotheses are checked in K_qualifies.
The maximal operator is the actual full Lebesgue integral over the dilation
variable followed by a supremum over *every positive real* scale. -/
theorem convolution_counterexample :
    eVariationOn input univ < eVariationOn (MK K input) univ := by
  rw [K_maximal_input]; exact maximal_variation_strict

end
end KernelInstability.TwoWall
