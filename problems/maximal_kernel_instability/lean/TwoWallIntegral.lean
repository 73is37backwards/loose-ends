module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

set_option warningAsError true

namespace KernelInstability.TwoWall
noncomputable section

/-- Odd cumulative mass, normalized to vanish at the origin. -/
def P (t : ℝ) : ℝ :=
  if t ≤ -13 then -7 else if t ≤ -12 then t+6 else if t ≤ 12 then t/2
  else if t ≤ 13 then t-6 else 7

def box (x r : ℝ) : ℝ := (P (x+r) - P (x-r)) / (2*r)
def mix (x r : ℝ) : ℝ := (23/24)*box x r + (1/24)*box x (2*r)
def maximal (x : ℝ) : ℝ := sSup (mix x '' Set.Ioi 0)

theorem prim_lipschitz (a b : ℝ) (hab : a ≤ b) : P b - P a ≤ b-a := by
  unfold P; split_ifs <;> linarith
theorem prim_bdd (a : ℝ) : -7 ≤ P a ∧ P a ≤ 7 := by
  unfold P; split_ifs <;> constructor <;> linarith
theorem odd_prim (a : ℝ) : P (-a) = -P a := by
  unfold P; split_ifs <;> linarith
theorem even_box (x r : ℝ) : box (-x) r = box x r := by
  unfold box
  rw [show -x+r = -(x-r) by ring, show -x-r = -(x+r) by ring, odd_prim, odd_prim]
  ring
theorem even_maximal (x : ℝ) : maximal (-x) = maximal x := by
  have eq : mix (-x) = mix x := by funext r; simp only [mix, even_box]
  simp only [maximal, eq]

theorem box_le_one (x r : ℝ) (hr : 0 < r) : box x r ≤ 1 := by
  unfold box; apply (div_le_iff₀ (by linarith : 0 < 2*r)).2
  linarith [prim_lipschitz (x-r) (x+r) (by linarith)]
theorem box_mass (x r : ℝ) (hr : 0 < r) : box x r ≤ 14/(2*r) := by
  unfold box; apply (div_le_div_iff_of_pos_right (by linarith : 0 < 2*r)).2
  linarith [(prim_bdd (x+r)).2,(prim_bdd (x-r)).1]
theorem mix_le_one (x r : ℝ) (hr : 0 < r) : mix x r ≤ 1 := by
  unfold mix
  linarith [box_le_one x r hr, box_le_one x (2*r) (by linarith)]
theorem le_maximal (x r : ℝ) (hr : 0 < r) : mix x r ≤ maximal x :=
  le_csSup ⟨1,by rintro _ ⟨s,hs,rfl⟩; exact mix_le_one x s hs⟩ ⟨r, hr, rfl⟩
theorem maximal_le (x u : ℝ) (h : ∀ r > 0, mix x r ≤ u) : maximal x ≤ u := by
  apply csSup_le
  · exact ⟨mix x 1, 1, by norm_num, rfl⟩
  · rintro _ ⟨r,hr,rfl⟩; exact h r hr

theorem peak_wall : maximal (25/2) = 1 := by
  apply le_antisymm (maximal_le _ _ (mix_le_one _))
  calc 1 = mix (25/2) (1/8) := by norm_num [mix,box,P]
       _ ≤ _ := le_maximal _ _ (by norm_num)
theorem peak_centre : 329/624 ≤ maximal 0 := by
  calc 329/624 = mix 0 13 := by norm_num [mix,box,P]
       _ ≤ _ := le_maximal _ _ (by norm_num)

private theorem num_small {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 11) :
    P (1+r)-P (1-r) = r := by unfold P; split_ifs <;> linarith
private theorem num_middle {r : ℝ} (h : 11 ≤ r) (h' : r ≤ 12) :
    P (1+r)-P (1-r) = (3*r-11)/2 := by unfold P; split_ifs <;> linarith
private theorem box_valley_bound {r : ℝ} (hr : 0 < r) : box 1 r ≤ 25/48 := by
  unfold box; apply (div_le_iff₀ (by linarith : 0 < 2*r)).2
  unfold P; split_ifs <;> linarith

theorem valley_mixture_bound (r : ℝ) (hr : 0 < r) : mix 1 r ≤ 589/1152 := by
  by_cases small : r ≤ 11
  · have eq : box 1 r = 1/2 := by
      unfold box; rw [num_small hr.le small]; field_simp
    unfold mix; rw [eq]; linarith [box_valley_bound (r := 2*r) (by linarith)]
  · by_cases mid : r ≤ 12
    · have hwide := box_mass 1 (2*r) (by linarith)
      have hn := num_middle (by linarith : 11 ≤ r) mid
      unfold mix
      calc
        _ ≤ (23/24)*((P (1+r)-P (1-r))/(2*r)) + (1/24)*(14/(2*(2*r))) := by
          unfold box at *; linarith
        _ ≤ 589/1152 := by
          rw [hn]; field_simp; nlinarith
    · have smallwide : 14/(2*(2*r)) ≤ 14/48 := by
        apply (div_le_iff₀ (by linarith : 0 < 2*(2*r))).2; linarith
      unfold mix; linarith [box_valley_bound hr, box_mass 1 (2*r) (by linarith)]
theorem valley : maximal 1 = 589/1152 := by
  apply le_antisymm (maximal_le _ _ valley_mixture_bound)
  calc 589/1152 = mix 1 12 := by norm_num [mix,box,P]
       _ ≤ _ := le_maximal _ _ (by norm_num)

theorem tail (x : ℝ) (hx : 10013 ≤ x) : maximal x ≤ 7/5000 := by
  apply maximal_le; intro r hr
  by_cases h : r ≤ 5000
  · have bz (s : ℝ) (hs : 0 < s) (hss : s ≤ 10000) : box x s = 0 := by
      have ps (u : ℝ) (hu : 13 ≤ u) : P u = 7 := by unfold P; split_ifs <;> linarith
      unfold box; rw [ps _ (by linarith), ps _ (by linarith)]; simp
    rw [mix,bz r hr (by linarith),bz (2*r) (by linarith) (by linarith)]
    norm_num
  · have bz (s : ℝ) (hs : 5000 ≤ s) : box x s ≤ 7/5000 := by
      apply (box_mass x s (by linarith)).trans
      apply (div_le_iff₀ (by linarith : 0 < 2*s)).2; linarith
    unfold mix; linarith [bz r (by linarith),bz (2*r) (by linarith)]

/-- A *finite* seven-point partition witnesses variation exceeding three. -/
theorem finite_witness :
    3 < |maximal (-(25/2)) - maximal (-10013)| +
        |maximal (-1) - maximal (-(25/2))| +
        |maximal 0 - maximal (-1)| + |maximal 1 - maximal 0| +
        |maximal (25/2) - maximal 1| + |maximal 10013 - maximal (25/2)| := by
  rw [even_maximal,even_maximal,even_maximal,peak_wall,valley]
  linarith [le_abs_self (1-maximal 10013),neg_le_abs (589/1152-1 : ℝ),
    le_abs_self (maximal 0-589/1152),neg_le_abs (589/1152-maximal 0),
    le_abs_self (1-589/1152 : ℝ),neg_le_abs (maximal 10013-1),
    peak_centre,tail 10013 (by norm_num)]

open MeasureTheory Set
open scoped ENNReal

/-- Left-continuous steps: values at the four endpoints are immaterial to averages. -/
def heav (c t : ℝ) : ℝ := if c < t then 1 else 0
def input (t : ℝ) : ℝ :=
  heav (-13) t - (1/2)*heav (-12) t + (1/2)*heav 12 t - heav 13 t
def cumulativeVar (t : ℝ) : ℝ :=
  heav (-13) t + (1/2)*heav (-12) t + (1/2)*heav 12 t + heav 13 t

theorem heav_monotone (c : ℝ) : Monotone (heav c) := by
  intro a b hab; unfold heav; split_ifs <;> linarith
theorem heav_bounds (c t : ℝ) : 0 ≤ heav c t ∧ heav c t ≤ 1 := by
  unfold heav; split_ifs <;> norm_num

theorem input_nonneg (t : ℝ) : 0 ≤ input t := by
  unfold input heav; split_ifs <;> norm_num <;> linarith

private theorem input_increment {a b : ℝ} (hab : a ≤ b) :
    |input b-input a| ≤ cumulativeVar b-cumulativeVar a := by
  unfold input cumulativeVar; apply abs_le.mpr
  constructor <;> linarith [heav_monotone (-13) hab,heav_monotone (-12) hab,
    heav_monotone 12 hab,heav_monotone 13 hab]
private theorem cumulative_bounds (a : ℝ) : 0 ≤ cumulativeVar a ∧ cumulativeVar a ≤ 3 := by
  unfold cumulativeVar
  constructor <;> linarith [(heav_bounds (-13) a).1,(heav_bounds (-12) a).1,
    (heav_bounds 12 a).1,(heav_bounds 13 a).1,(heav_bounds (-13) a).2,
    (heav_bounds (-12) a).2,(heav_bounds 12 a).2,(heav_bounds 13 a).2]

theorem input_variation : eVariationOn input Set.univ ≤ 3 := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, _⟩⟩
  have monot (a b : ℝ) (hab : a ≤ b) : 0 ≤ cumulativeVar b-cumulativeVar a :=
    (abs_nonneg _).trans (input_increment hab)
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (cumulativeVar (u (i+1))-cumulativeVar (u i)) := by
      apply Finset.sum_le_sum; intro i _
      rw [edist_dist,Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (input_increment (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (cumulativeVar (u n) - cumulativeVar (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => monot _ _ (hu (Nat.le_succ i))),
          Finset.sum_range_sub (fun k => cumulativeVar (u k))]
    _ ≤ 3 := by
      calc _ ≤ ENNReal.ofReal 3 := ENNReal.ofReal_le_ofReal (by linarith [(cumulative_bounds (u n)).2,(cumulative_bounds (u 0)).1])
           _ = _ := by norm_num

def seven : ℕ → ℝ
  | 0 => -10013
  | 1 => -(25/2)
  | 2 => -1
  | 3 => 0
  | 4 => 1
  | 5 => 25/2
  | _ => 10013

theorem seven_mono : Monotone seven := by
  apply monotone_nat_of_le_succ; intro i
  rcases i with _|i <;> norm_num [seven]
  rcases i with _|i <;> norm_num [seven]
  rcases i with _|i <;> norm_num [seven]
  rcases i with _|i <;> norm_num [seven]
  rcases i with _|i <;> norm_num [seven]
  rcases i with _|i <;> norm_num [seven]

theorem output_variation : 3 < eVariationOn maximal Set.univ := by
  have h : (3:ℝ) < ∑ i ∈ Finset.range 6, |maximal (seven (i+1))-maximal (seven i)| := by
    simpa [Finset.sum_range_succ,seven] using finite_witness
  calc (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
       _ < ENNReal.ofReal (∑ i ∈ Finset.range 6, |maximal (seven (i+1))-maximal (seven i)|) := by
         apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr; exact h
       _ = ∑ i ∈ Finset.range 6, edist (maximal (seven (i+1))) (maximal (seven i)) := by
         rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
         simp only [edist_dist,Real.dist_eq]
       _ ≤ eVariationOn maximal Set.univ := eVariationOn.sum_le seven_mono (by simp)

theorem step_integral {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ t in a..b, heav c t) = max (b-c) 0-max (a-c) 0 := by
  have he : heav c = (Set.Ioi c).indicator (fun _ => (1:ℝ)) := by
    funext x; simp [heav,Set.indicator]
  rw [intervalIntegral.integral_of_le hab,he,integral_indicator_const 1 measurableSet_Ioi,
      measureReal_restrict_apply measurableSet_Ioi,Set.inter_comm,Set.Ioc_inter_Ioi,Real.volume_real_Ioc]
  simp only [smul_eq_mul,mul_one]
  rcases le_total b c with bc | cb
  · rw [max_eq_right (hab.trans bc),max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · rcases le_total a c with ac | ca
    · simp [max_eq_right ac,max_eq_left (sub_nonneg.mpr cb),max_eq_right (sub_nonpos.mpr ac)]
    · simp [max_eq_left ca,max_eq_left (sub_nonneg.mpr hab),max_eq_left (sub_nonneg.mpr cb),max_eq_left (sub_nonneg.mpr ca)]

private theorem rep_prim (x : ℝ) :
    P x = -7 + max (x-(-13)) 0 - (1/2)*max (x-(-12)) 0 +
      (1/2)*max (x-12) 0-max (x-13) 0 := by
  unfold P; simp only [max_def]; split_ifs <;> linarith

theorem input_integral {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, input t) = P b-P a := by
  have hi (c : ℝ) : IntervalIntegrable (heav c) volume a b := (heav_monotone c).intervalIntegrable
  unfold input
  rw [intervalIntegral.integral_sub (((hi (-13)).sub ((hi (-12)).const_mul (1/2))).add ((hi 12).const_mul (1/2))) (hi 13),
      intervalIntegral.integral_add ((hi (-13)).sub ((hi (-12)).const_mul (1/2))) ((hi 12).const_mul (1/2)),
      intervalIntegral.integral_sub (hi (-13)) ((hi (-12)).const_mul (1/2)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp only [step_integral hab,rep_prim]
  ring

/-- Centred convolution maximal operator for the density (23/24)U₁+(1/24)U₂,
written in its exact equivalent interval-integral form. -/
def intervalMax (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun r : ℝ => (23/24)*((∫ t in (x-r)..(x+r), |f t|)/(2*r))+
    (1/24)*((∫ t in (x-2*r)..(x+2*r), |f t|)/(2*(2*r)))) '' Set.Ioi 0)

theorem intervalMax_eq : intervalMax input = maximal := by
  funext x; unfold intervalMax maximal; congr 1
  apply Set.image_congr; intro r hr
  have hr' : 0 < r := hr
  simp only [abs_of_nonneg (input_nonneg _),input_integral (show x-r ≤ x+r by linarith),
    input_integral (show x-2*r ≤ x+2*r by linarith),mix,box]

/-- Sharp-constant contraction actually fails for BV and bona fide Lebesgue
interval averages, not merely for a finite surrogate of the scale supremum. -/
theorem maximal_variation_strict :
    eVariationOn input Set.univ < eVariationOn (intervalMax input) Set.univ := by
  rw [intervalMax_eq]; exact input_variation.trans_lt output_variation

end
end KernelInstability.TwoWall
