module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace MelzakCylinder

open Finset

noncomputable section

private theorem sum_pow_two (n : ℕ) : ∑ j ∈ range n, (2:ℝ)^j = (2:ℝ)^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

/-- The portion of an increasing geometric series whose terms are at most a
threshold has total mass at most twice that threshold. -/
theorem low_scale_sum (n : ℕ) (t : ℝ) (ht : 0≤t) :
    ∑ j ∈ range n, (if (2:ℝ)^j≤t then (2:ℝ)^j else 0) ≤ 2*t := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : (2:ℝ)^n≤t
    · rw [ite_eq_left h]
      have hsum : ∑ j ∈ range n, (if (2:ℝ)^j≤t then (2:ℝ)^j else 0) ≤
          ∑ j ∈ range n, (2:ℝ)^j := by
        apply sum_le_sum
        intro j _
        split_ifs <;> first | exact le_rfl | positivity
      rw [sum_pow_two] at hsum
      linarith
    · rw [ite_eq_right h,add_zero]
      exact ih

private theorem pow_two_inv_succ (j : ℕ) : ((2:ℝ)^(j+1))⁻¹ = (1/2)*((2:ℝ)^j)⁻¹ := by
  rw [pow_succ,mul_inv_rev,one_div]

private theorem sum_inv_pow_two_le (n : ℕ) :
    ∑ j ∈ range n, ((2:ℝ)^j)⁻¹ ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_two_inv_succ]
    rw [← mul_sum]
    norm_num
    linarith

/-- The inverse geometric mass strictly above a positive threshold is at
most two divided by the threshold. This includes empty index sets. -/
theorem high_inverse_scale_sum (n : ℕ) (t : ℝ) (ht : 0<t) :
    ∑ j ∈ range n, (if t<(2:ℝ)^j then ((2:ℝ)^j)⁻¹ else 0) ≤ 2/t := by
  induction n generalizing t with
  | zero => simp; positivity
  | succ n ih =>
    by_cases h : t<1
    · have hsum : ∑ j ∈ range (n+1), (if t<(2:ℝ)^j then ((2:ℝ)^j)⁻¹ else 0) ≤
          ∑ j ∈ range (n+1), ((2:ℝ)^j)⁻¹ := by
        apply sum_le_sum
        intro j _
        split_ifs <;> first | exact le_rfl | positivity
      calc
        _ ≤ _ := hsum.trans (sum_inv_pow_two_le (n+1))
        _ ≤ _ := (le_div_iff₀ ht).2 (by linarith)
    · have ht1 : 1≤t := le_of_not_gt h
      have h0 : ¬ t<(2:ℝ)^0 := by simpa [not_lt] using ht1
      rw [sum_range_succ',ite_eq_right h0,add_zero]
      have hshift (j : ℕ) : (if t<(2:ℝ)^(j+1) then ((2:ℝ)^(j+1))⁻¹ else 0) =
          (1/2)*(if t/2<(2:ℝ)^j then ((2:ℝ)^j)⁻¹ else 0) := by
        have he : t<(2:ℝ)^(j+1) ↔ t/2<(2:ℝ)^j := by
          rw [pow_succ,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
        by_cases hh : t/2<(2:ℝ)^j
        · rw [ite_eq_left (he.mpr hh),ite_eq_left hh,pow_two_inv_succ]
        · rw [ite_eq_right (fun h => hh (he.mp h)),ite_eq_right hh,mul_zero]
      simp_rw [hshift]
      rw [← mul_sum]
      have hrec := ih (t/2) (by positivity)
      calc
        _ ≤ (1/2)*(2/(t/2)) := mul_le_mul_of_nonneg_left hrec (by norm_num)
        _ = _ := by field_simp [ht.ne']

/-- The geometric split for arbitrary coefficients with two coordinate caps. -/
theorem geometric_scale_bound {n : ℕ} (a : Fin n → ℝ) (M W : ℝ)
    (hM : 0<M) (hW : 0<W)
    (habs : ∀ j, |a j|≤M) (hw : ∀ j, (2:ℝ)^j.val*|a j|≤W) :
    ∑ j : Fin n, (2:ℝ)^j.val*(a j)^2 ≤ 4*W*M := by
  let t := W/M
  have ht : 0<t := div_pos hW hM
  have hpoint (j : Fin n) : (2:ℝ)^j.val*(a j)^2 ≤
      M^2*(if (2:ℝ)^j.val≤t then (2:ℝ)^j.val else 0) +
      W^2*(if t<(2:ℝ)^j.val then ((2:ℝ)^j.val)⁻¹ else 0) := by
    have hp : (0:ℝ)<(2:ℝ)^j.val := by positivity
    by_cases he : (2:ℝ)^j.val≤t
    · rw [ite_eq_left he,ite_eq_right (not_lt.mpr he),mul_zero,add_zero]
      have ha2 : (a j)^2 ≤ M^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (habs j) 2
      calc
        _ ≤ (2:ℝ)^j.val*M^2 := mul_le_mul_of_nonneg_left ha2 hp.le
        _ = _ := by ring
    · have he' : t<(2:ℝ)^j.val := lt_of_not_ge he
      rw [ite_eq_right he,ite_eq_left he',mul_zero,zero_add,← div_eq_mul_inv]
      apply (le_div_iff₀ hp).2
      have hs := pow_le_pow_left₀ (mul_nonneg hp.le (abs_nonneg (a j))) (hw j) 2
      rw [mul_pow,sq_abs] at hs
      calc
        _ = ((2:ℝ)^j.val)^2*(a j)^2 := by ring
        _ ≤ _ := hs
  have hlow : ∑ j : Fin n, (if (2:ℝ)^j.val≤t then (2:ℝ)^j.val else 0) ≤ 2*t := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if (2:ℝ)^j≤t then (2:ℝ)^j else 0)]
    exact low_scale_sum n t ht.le
  have hhigh : ∑ j : Fin n, (if t<(2:ℝ)^j.val then ((2:ℝ)^j.val)⁻¹ else 0) ≤ 2/t := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if t<(2:ℝ)^j then ((2:ℝ)^j)⁻¹ else 0)]
    exact high_inverse_scale_sum n t ht
  calc
    _ ≤ ∑ j : Fin n, (M^2*(if (2:ℝ)^j.val≤t then (2:ℝ)^j.val else 0) +
        W^2*(if t<(2:ℝ)^j.val then ((2:ℝ)^j.val)⁻¹ else 0)) :=
      sum_le_sum fun j _ => hpoint j
    _ = M^2*(∑ j : Fin n, (if (2:ℝ)^j.val≤t then (2:ℝ)^j.val else 0)) +
        W^2*(∑ j : Fin n, (if t<(2:ℝ)^j.val then ((2:ℝ)^j.val)⁻¹ else 0)) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ M^2*(2*t)+W^2*(2/t) := add_le_add
      (mul_le_mul_of_nonneg_left hlow (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hhigh (sq_nonneg _))
    _ = _ := by dsimp [t]; field_simp [hM.ne',hW.ne']; ring

/-- The required inequality for a unit vector after geometric anisotropic
stretch. Here the index j attains the largest absolute coordinate. -/
theorem scale_max_coordinate {n : ℕ} (a : Fin n → ℝ) (j : Fin n)
    (hmax : ∀ i, |a i|≤|a j|)
    (hunit : ∑ i : Fin n, (2:ℝ)^i.val*(a i)^2 = 1) :
    1 ≤ 4*(Real.sqrt (∑ i : Fin n, ((2:ℝ)^i.val*a i)^2))*|a j| := by
  let W := Real.sqrt (∑ i : Fin n, ((2:ℝ)^i.val*a i)^2)
  have hM : 0 < |a j| := by
    by_contra hn
    have hj0 : |a j|=0 := le_antisymm (le_of_not_gt hn) (abs_nonneg _)
    have hai (i : Fin n) : a i=0 := by
      apply abs_eq_zero.mp
      exact le_antisymm ((hmax i).trans hj0.le) (abs_nonneg _)
    simp [hai] at hunit
  have hw (i : Fin n) : (2:ℝ)^i.val*|a i|≤W := by
    have hsingle : ((2:ℝ)^i.val*a i)^2 ≤ ∑ l : Fin n, ((2:ℝ)^l.val*a l)^2 :=
      single_le_sum (f := fun l : Fin n => ((2:ℝ)^l.val*a l)^2) (fun l _ => sq_nonneg _) (mem_univ i)
    have hr := Real.sqrt_le_sqrt hsingle
    rw [Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^i.val)] at hr
    exact hr
  have hW : 0<W := (mul_pos (by positivity) hM).trans_le (hw j)
  have hh := geometric_scale_bound a |a j| W hM hW hmax hw
  rw [hunit] at hh
  exact hh

end
end MelzakCylinder
