module

public import problems.erdos_divisor_gap_ratio_continuity.lean.Identity
public import problems.erdos_divisor_gap_ratio_continuity.lean.EnvelopeLower

@[expose] public section
open Finset MeasureTheory Set
namespace GapRatio
noncomputable section
open Occupancy

theorem exp_gap_le_scaled_min (s d:ℝ) (_hs:0<s) (hd:0≤d) :
    1-Real.exp (-s*d) ≤ max 1 s * min 1 d := by
  by_cases h:d≤1
  · rw [min_eq_right h]
    have H := Real.add_one_le_exp (-s*d)
    exact (by linarith : 1-Real.exp (-s*d)≤s*d).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
  · rw [min_eq_left (le_of_not_ge h),mul_one]
    exact (by linarith [Real.exp_pos (-s*d)] : 1-Real.exp (-s*d)≤1).trans (le_max_left _ _)

theorem envelope_list_upper (s:ℝ) (hs:0<s) (l:List ℝ) (hl:l.Pairwise (·≤·)) :
    s*(∫ x,envelope s l.toFinset x) ≤ max 1 s * lengthList 1 l := by
  induction l with
  | nil => simp [lengthList,coverList]
  | cons a l ih =>
    cases l with
    | nil =>
      rw [envelope_sorted_integral s hs _ hl]
      simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,expGapSum,sub_zero]
      have hlen : lengthList 1 [a]=1 := by simp [lengthList,coverList]
      rw [hlen,mul_one]
      exact le_max_left _ _
    | cons b l =>
      have hab := (List.pairwise_cons.mp hl).1 b (by simp)
      have hs' := (List.pairwise_cons.mp hl).2
      have H := ih hs'
      rw [envelope_cons_cons s a b l hs hab hs',
        integral_add ((kernel_integrable s a hs).integrableOn.integrable_indicator measurableSet_Ico)
          (envelope_integrable s (b::l).toFinset hs),
        integral_indicator measurableSet_Ico,kernel_interval_integral s a b hs hab,mul_add,
        lengthList_cons_cons 1 a b l (by norm_num) hab hs',mul_add]
      have hc : s*((1-Real.exp (-s*(b-a)))/s)=1-Real.exp (-s*(b-a)) := by field_simp [hs.ne']
      rw [hc]
      exact add_le_add (exp_gap_le_scaled_min s (b-a) hs (sub_nonneg.mpr hab)) H

theorem envelope_cover_upper (s:ℝ) (hs:0<s) (A:Finset ℝ) :
    s*(∫ x,envelope s A x) ≤ max 1 s*length 1 A := by
  have H := envelope_list_upper s hs A.sort (Finset.pairwise_sort A (·≤·))
  simpa only [Finset.sort_toFinset, length, cover_eq_list, lengthList] using H

theorem ratioDeficit_le_scaled_occupancy (r:ℝ) (hr:0<r) (n:ℕ) :
    ratioDeficit r n ≤ max 1 (r*Real.log 2)*occupancy n := by
  have H := envelope_cover_upper (r*Real.log 2) (ratioRate_pos r hr) (divisorCenters n)
  unfold ratioDeficit occupancy
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right H (by positivity)

end
end GapRatio

#print axioms GapRatio.ratioDeficit_le_scaled_occupancy

