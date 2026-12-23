module

public import problems.maximal_kernel_instability.lean.BoxConvolution
public import problems.maximal_kernel_instability.lean.KernelTransfer

@[expose] public section

set_option warningAsError true
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KernelInstability.TwoWall
open KernelInstability
noncomputable section

def pad (t : ℝ) : ℝ := heav (-40) t - heav 40 t
def F (B t : ℝ) : ℝ := input t + B*pad t

theorem pad_range (t : ℝ) : 0 ≤ pad t ∧ pad t ≤ 1 := by
  unfold pad heav; split_ifs <;> constructor <;> linarith
theorem pad_measurable : Measurable pad :=
  (heav_monotone (-40)).measurable.sub (heav_monotone 40).measurable
theorem F_measurable (B : ℝ) : Measurable (F B) :=
  input_measurable.add (measurable_const.mul pad_measurable)
theorem F_bound {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : 0 ≤ F B t ∧ F B t ≤ B+1 := by
  unfold F; have h0 := mul_nonneg hB (pad_range t).1
  have h1 := mul_le_mul_of_nonneg_left (pad_range t).2 hB
  constructor <;> linarith [input_nonneg t,input_le_one t]
theorem F_norm {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : ‖F B t‖ ≤ B+1 := by
  simp only [Real.norm_eq_abs,abs_of_nonneg (F_bound hB t).1]; exact (F_bound hB t).2
theorem F_support (B t : ℝ) (ht : 40 < |t|) : F B t = 0 := by
  rcases lt_abs.mp ht with h|h <;>
    unfold F input pad heav <;> split_ifs <;> linarith

theorem heav_cont {c t : ℝ} (h : c ≠ t) : ContinuousAt (heav c) t := by
  rcases lt_or_gt_of_ne h with h | h
  · apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with z hz
    simp [heav,show c < z from hz]
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with z hz
    simp [heav,not_lt.mpr (le_of_lt (show z < c from hz))]

theorem F_cont (B x : ℝ) (h1 : (-40:ℝ) ≠ x) (h2 : (-13:ℝ) ≠ x) (h3 : (-12:ℝ) ≠ x)
    (h4 : (12:ℝ) ≠ x) (h5 : (13:ℝ) ≠ x) (h6 : (40:ℝ) ≠ x) : ContinuousAt (F B) x := by
  unfold F input pad
  exact ((((heav_cont h2).sub (continuousAt_const.mul (heav_cont h3))).add
    (continuousAt_const.mul (heav_cont h4))).sub (heav_cont h5)).add
    (continuousAt_const.mul ((heav_cont h1).sub (heav_cont h6)))

def J (B t : ℝ) : ℝ := cumulativeVar t + B*(heav (-40) t + heav 40 t)
theorem J_range {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : 0 ≤ J B t ∧ J B t ≤ 3+2*B := by
  have hb (x : ℝ) : 0 ≤ cumulativeVar x ∧ cumulativeVar x ≤ 3 := by
    unfold cumulativeVar
    constructor <;> linarith [(heav_bounds (-13) x).1,(heav_bounds (-12) x).1,
      (heav_bounds 12 x).1,(heav_bounds 13 x).1,(heav_bounds (-13) x).2,
      (heav_bounds (-12) x).2,(heav_bounds 12 x).2,(heav_bounds 13 x).2]
  have hc : heav (-40) t + heav 40 t ≤ 2 := by linarith [(heav_bounds (-40) t).2,(heav_bounds 40 t).2]
  have hd : 0 ≤ heav (-40) t + heav 40 t := add_nonneg (heav_bounds _ _).1 (heav_bounds _ _).1
  unfold J; constructor
  · exact add_nonneg (hb t).1 (mul_nonneg hB hd)
  · linarith [mul_le_mul_of_nonneg_left hc hB,(hb t).2]

theorem J_increment {B a b : ℝ} (hB : 0 ≤ B) (hab : a ≤ b) :
    |F B b - F B a| ≤ J B b - J B a := by
  have h1 := mul_le_mul_of_nonneg_left (heav_monotone (-40) hab) hB
  have h2 := mul_le_mul_of_nonneg_left (heav_monotone 40 hab) hB
  unfold J F input pad cumulativeVar; apply abs_le.mpr
  constructor <;> linarith [heav_monotone (-13) hab,heav_monotone (-12) hab,
    heav_monotone 12 hab,heav_monotone 13 hab]
theorem F_variation {B : ℝ} (hB : 0 ≤ B) : eVariationOn (F B) univ ≤ ENNReal.ofReal (3+2*B) := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, _⟩⟩
  have monot (a b : ℝ) (hab : a ≤ b) : 0 ≤ J B b-J B a :=
    (abs_nonneg _).trans (J_increment hB hab)
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (J B (u (i+1))-J B (u i)) := by
      apply Finset.sum_le_sum; intro i _
      rw [edist_dist,Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (J_increment hB (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (J B (u n) - J B (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => monot _ _ (hu (Nat.le_succ i))),
          Finset.sum_range_sub (fun k => J B (u k))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [(J_range hB (u n)).2,(J_range hB (u 0)).1])

def ramp (t : ℝ) : ℝ := max (t+40) 0-max (t-40) 0
theorem ramp_lip {a b : ℝ} (hab : a ≤ b) : ramp b-ramp a ≤ b-a := by
  unfold ramp; simp only [max_def]; split_ifs <;> linarith

theorem F_integral (B : ℝ) {a b : ℝ} (hab : a ≤ b) :
   (∫ t in a..b, F B t) = P b-P a + B*(ramp b-ramp a) := by
  have hi (c : ℝ) : IntervalIntegrable (heav c) volume a b := (heav_monotone c).intervalIntegrable
  have ii : IntervalIntegrable input volume a b :=
    (((hi (-13)).sub ((hi (-12)).const_mul (1/2))).add ((hi 12).const_mul (1/2))).sub (hi 13)
  unfold F pad
  rw [intervalIntegral.integral_add ii (((hi (-40)).sub (hi 40)).const_mul B),input_integral hab,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hi (-40)) (hi 40),
    step_integral hab,step_integral hab]
  unfold ramp; simp only [sub_neg_eq_add]; ring

theorem F_average {B : ℝ} (hB : 0 ≤ B) (x r : ℝ) (hr : 0 < r) :
  Avg K (F B) x r = mix x r +
    B*((23/24)*((ramp (x+r)-ramp (x-r))/(2*r))+
        (1/24)*((ramp (x+2*r)-ramp (x-2*r))/(2*(2*r)))) := by
  rw [K_average (F B) (F_measurable B) (B+1) (F_norm hB) x r hr,
    F_integral B (show x-r ≤ x+r by linarith),F_integral B (show x-2*r ≤ x+2*r by linarith)]
  unfold mix box; ring

theorem F_avg_le {B : ℝ} (hB : 0 ≤ B) (x r : ℝ) (hr : 0 < r) :
    Avg K (F B) x r ≤ B + mix x r := by
  have h (s : ℝ) (hs : 0 < s) : (ramp (x+s)-ramp (x-s))/(2*s) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*s)).2
    linarith [ramp_lip (show x-s ≤ x+s by linarith)]
  have hw : (23/24)*((ramp (x+r)-ramp (x-r))/(2*r))+
        (1/24)*((ramp (x+2*r)-ramp (x-2*r))/(2*(2*r))) ≤ 1 := by
    linarith [h r hr,h (2*r) (by linarith)]
  rw [F_average hB x r hr]
  linarith [mul_le_mul_of_nonneg_left hw hB]

theorem F_max_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : Maximal K (F B) x ≤ B+maximal x := by
  apply posSup_le; intro r hr
  exact (F_avg_le hB x r hr).trans (add_le_add_right (le_maximal x r hr) B)
theorem F_le_max {B : ℝ} (hB : 0 ≤ B) (x r : ℝ) (hr : 0 < r) :
    Avg K (F B) x r ≤ Maximal K (F B) x := by
  apply le_posSup _ (B+1) _ r hr
  intro t ht; exact (F_avg_le hB x t ht).trans (add_le_add_right (mix_le_one x t ht) B)

theorem padded_walls {B : ℝ} (hB : 0 ≤ B) :
  B+1 ≤ Maximal K (F B) (-(25/2)) ∧ B+1 ≤ Maximal K (F B) (25/2) := by
  constructor
  · apply le_trans _ (F_le_max hB _ (1/8) (by norm_num))
    rw [F_average hB _ _ (by norm_num)]; norm_num [mix,box,P,ramp]; linarith
  · apply le_trans _ (F_le_max hB _ (1/8) (by norm_num))
    rw [F_average hB _ _ (by norm_num)]; norm_num [mix,box,P,ramp]; linarith
theorem padded_centre {B : ℝ} (hB : 0 ≤ B) :
    B+329/624 ≤ Maximal K (F B) 0 := by
  apply le_trans _ (F_le_max hB _ 13 (by norm_num))
  rw [F_average hB _ _ (by norm_num)]; norm_num [mix,box,P,ramp]; linarith
theorem padded_valleys {B : ℝ} (hB : 0 ≤ B) :
    Maximal K (F B) (-1) ≤ B+589/1152 ∧ Maximal K (F B) 1 ≤ B+589/1152 := by
  constructor
  · simpa only [even_maximal,valley] using F_max_le hB (-1)
  · simpa only [valley] using F_max_le hB 1

end
end KernelInstability.TwoWall
