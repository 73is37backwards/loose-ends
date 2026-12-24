module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public section
namespace ShadowSimplex
open Set
noncomputable section

def ratio (n : ℕ) (t : ℝ) : ℝ :=
  (2 * (n : ℝ) * (max (1-t) 0)^n - ((n : ℝ)+1) * (max (1-2*t) 0)^n) / ((n : ℝ)-1)

def poly (n : ℕ) (t : ℝ) : ℝ :=
  2 * (n : ℝ) * (1-t)^n - ((n : ℝ)+1) * (1-2*t)^n

lemma ratio_eq_poly {n : ℕ} {t : ℝ} (ht : t ≤ 1/2) :
  ratio n t = poly n t / ((n : ℝ)-1) := by
  unfold ratio poly
  rw [max_eq_left (by linarith : 0 ≤ 1-t), max_eq_left (by linarith : 0 ≤ 1-2*t)]

lemma poly_hasDerivAt (n : ℕ) (t : ℝ) : HasDerivAt (poly n) (2 * (n : ℝ) * (((n : ℝ)+1) * (1-2*t)^(n-1) - (n : ℝ)*(1-t)^(n-1))) t := by
  unfold poly
  have h1 : HasDerivAt (fun x : ℝ => 1-x) (-1) t := by convert (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t) using 1 <;> first | rfl | norm_num
  have h2 : HasDerivAt (fun x : ℝ => 1-2*x) (-2) t := by convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1 <;> first | rfl | norm_num
  convert ((h1.pow n).const_mul (2*(n:ℝ))).sub ((h2.pow n).const_mul ((n:ℝ)+1)) using 1; ring

lemma root_exists {n : ℕ} (hn : 2 ≤ n) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r^(n-1) = (n:ℝ)/((n:ℝ)+1) := by
  let r := ((n:ℝ)/((n:ℝ)+1)) ^ ((↑(n-1) : ℝ)⁻¹)
  have nh : 0 < (n:ℝ) := by positivity
  have bpos : 0 < (n:ℝ)/((n:ℝ)+1) := by positivity
  have bsmall : (n:ℝ)/((n:ℝ)+1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have ne : n-1 ≠ 0 := by omega
  refine ⟨r, Real.rpow_pos_of_pos bpos _, ?_, ?_⟩
  · dsimp [r]; exact Real.rpow_lt_one (le_of_lt bpos) bsmall (by positivity)
  · dsimp [r]; exact Real.rpow_inv_natCast_pow (le_of_lt bpos) ne

lemma optPoint_props {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    0 < (1-r)/(2-r) ∧ (1-r)/(2-r) < 1/2 := by
  constructor
  · exact div_pos (by linarith) (by linarith)
  · apply (div_lt_iff₀ (by linarith : 0<2-r)).2; linarith

lemma slope_before {n : ℕ} {r t : ℝ} (hn : 2≤n) (hr : 0<r) (hr1 : r<1)
    (hroot : r^(n-1) = (n:ℝ)/((n:ℝ)+1))
    (_ht0 : 0≤t) (ht : t ≤ (1-r)/(2-r)) :
    0 ≤ 2 * (n:ℝ) * (((n:ℝ)+1)*(1-2*t)^(n-1) - (n:ℝ)*(1-t)^(n-1)) := by
  have hb : (1-r)/(2-r) < 1/2 := (optPoint_props hr hr1).2
  have htr := (le_div_iff₀ (by linarith : 0<2-r)).1 ht
  have hcomp : r*(1-t) ≤ 1-2*t := by nlinarith
  have hpos : 0≤r*(1-t) := mul_nonneg (le_of_lt hr) (by linarith)
  have hp := pow_le_pow_left₀ hpos hcomp (n-1)
  rw [mul_pow, hroot] at hp
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have hl := mul_le_mul_of_nonneg_left hp (le_of_lt hn1)
  have he : ((n:ℝ)+1)*((n:ℝ)/((n:ℝ)+1)*(1-t)^(n-1)) = (n:ℝ)*(1-t)^(n-1) := by field_simp
  rw [he] at hl
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hl)

lemma slope_after {n : ℕ} {r t : ℝ} (hn : 2≤n) (hr : 0<r) (hr1 : r<1)
    (hroot : r^(n-1) = (n:ℝ)/((n:ℝ)+1))
    (ht : (1-r)/(2-r) ≤ t) (ht1 : t ≤ 1/2) :
    2 * (n:ℝ) * (((n:ℝ)+1)*(1-2*t)^(n-1) - (n:ℝ)*(1-t)^(n-1)) ≤ 0 := by
  have htr := (div_le_iff₀ (by linarith : 0<2-r)).1 ht
  have hcomp : 1-2*t ≤ r*(1-t) := by nlinarith
  have hpos : 0≤1-2*t := by linarith
  have hp := pow_le_pow_left₀ hpos hcomp (n-1)
  rw [mul_pow, hroot] at hp
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have hl := mul_le_mul_of_nonneg_left hp (le_of_lt hn1)
  have he : ((n:ℝ)+1)*((n:ℝ)/((n:ℝ)+1)*(1-t)^(n-1)) = (n:ℝ)*(1-t)^(n-1) := by field_simp
  rw [he] at hl
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl)

lemma slope_before_strict {n : ℕ} {r t : ℝ} (hn : 2≤n) (hr : 0<r) (hr1 : r<1)
    (hroot : r^(n-1) = (n:ℝ)/((n:ℝ)+1))
    (_ht0 : 0≤t) (ht : t < (1-r)/(2-r)) :
    0 < 2 * (n:ℝ) * (((n:ℝ)+1)*(1-2*t)^(n-1) - (n:ℝ)*(1-t)^(n-1)) := by
  have hb : (1-r)/(2-r) < 1/2 := (optPoint_props hr hr1).2
  have htr := (lt_div_iff₀ (by linarith : 0<2-r)).1 ht
  have hcomp : r*(1-t) < 1-2*t := by nlinarith
  have hpos : 0≤r*(1-t) := mul_nonneg (le_of_lt hr) (by linarith)
  have hp := pow_lt_pow_left₀ hcomp hpos (by omega : n-1≠0)
  rw [mul_pow, hroot] at hp
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have hl := mul_lt_mul_of_pos_left hp hn1
  have he : ((n:ℝ)+1)*((n:ℝ)/((n:ℝ)+1)*(1-t)^(n-1)) = (n:ℝ)*(1-t)^(n-1) := by field_simp
  rw [he] at hl
  exact mul_pos (by positivity) (sub_pos.mpr hl)

lemma slope_after_strict {n : ℕ} {r t : ℝ} (hn : 2≤n) (hr : 0<r) (hr1 : r<1)
    (hroot : r^(n-1) = (n:ℝ)/((n:ℝ)+1))
    (ht : (1-r)/(2-r) < t) (ht1 : t ≤ 1/2) :
    2 * (n:ℝ) * (((n:ℝ)+1)*(1-2*t)^(n-1) - (n:ℝ)*(1-t)^(n-1)) < 0 := by
  have htr := (div_lt_iff₀ (by linarith : 0<2-r)).1 ht
  have hcomp : 1-2*t < r*(1-t) := by nlinarith
  have hpos : 0≤1-2*t := by linarith
  have hp := pow_lt_pow_left₀ hcomp hpos (by omega : n-1≠0)
  rw [mul_pow, hroot] at hp
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have hl := mul_lt_mul_of_pos_left hp hn1
  have he : ((n:ℝ)+1)*((n:ℝ)/((n:ℝ)+1)*(1-t)^(n-1)) = (n:ℝ)*(1-t)^(n-1) := by field_simp
  rw [he] at hl
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hl)

lemma ratio_max {n : ℕ} {r : ℝ} (hn : 2≤n) (hr : 0<r) (hr1 : r<1)
    (hroot : r^(n-1) = (n:ℝ)/((n:ℝ)+1)) (t : ℝ) (ht0 : 0≤t) :
    ratio n t ≤ ratio n ((1-r)/(2-r)) := by
  let z := (1-r)/(2-r)
  have hz0 : 0 < z := (optPoint_props hr hr1).1
  have hz1 : z < 1/2 := (optPoint_props hr hr1).2
  have hd : Differentiable ℝ (poly n) := fun x => (poly_hasDerivAt n x).differentiableAt
  have hn1 : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hb : ∀ s ∈ Icc 0 z, poly n s ≤ poly n z := by
    have hm : MonotoneOn (poly n) (Icc 0 z) := monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hd.continuous.continuousOn hd.differentiableOn (by
      intro x hx
      have hx' := interior_subset hx
      rw [(poly_hasDerivAt n x).deriv]
      exact slope_before hn hr hr1 hroot hx'.1 hx'.2)
    intro s hs
    exact hm hs ⟨le_of_lt hz0, le_rfl⟩ hs.2
  have ha : ∀ s ∈ Icc z (1/2:ℝ), poly n s ≤ poly n z := by
    have hm : AntitoneOn (poly n) (Icc z (1/2:ℝ)) := antitoneOn_of_deriv_nonpos (convex_Icc z (1/2:ℝ)) hd.continuous.continuousOn hd.differentiableOn (by
      intro x hx
      have hx' := interior_subset hx
      rw [(poly_hasDerivAt n x).deriv]
      exact slope_after hn hr hr1 hroot hx'.1 hx'.2)
    intro s hs
    exact hm ⟨le_rfl, le_of_lt hz1⟩ hs hs.1
  change ratio n t ≤ ratio n z
  by_cases ht : t ≤ 1/2
  · rw [ratio_eq_poly ht, ratio_eq_poly (le_of_lt hz1)]
    apply (div_le_div_iff_of_pos_right hn1).2
    by_cases htz : t ≤ z
    · exact hb t ⟨ht0, htz⟩
    · exact ha t ⟨le_of_not_ge htz, ht⟩
  · have hth : (1/2:ℝ) ≤ t := le_of_not_ge ht
    have h₁ : max (1-t) 0 ≤ (1/2:ℝ) := max_le (by linarith) (by linarith)
    have hp := pow_le_pow_left₀ (le_max_right (1-t) 0) h₁ n
    calc
      ratio n t ≤ ratio n (1/2) := by
        unfold ratio
        rw [max_eq_right (by linarith : 1-2*t≤0)]
        norm_num
        rw [zero_pow (by omega : n≠0)]
        apply (div_le_div_iff_of_pos_right hn1).2
        nlinarith [mul_le_mul_of_nonneg_left hp (show 0≤2*(n:ℝ) by positivity)]
      _ ≤ ratio n z := by
        rw [ratio_eq_poly le_rfl, ratio_eq_poly (le_of_lt hz1)]
        exact (div_le_div_iff_of_pos_right hn1).2 (ha _ ⟨le_of_lt hz1, le_rfl⟩)

lemma ratio_opt_value {n : ℕ} {r : ℝ} (hn : 2≤n) (hr : 0<r) (hr1 : r<1)
    (hroot : r^(n-1) = (n:ℝ)/((n:ℝ)+1)) :
    ratio n ((1-r)/(2-r)) = (n:ℝ)/(((n:ℝ)-1)*(2-r)^(n-1)) := by
  have hden : 2-r ≠ 0 := by linarith
  have hfirst : 1-(1-r)/(2-r)=1/(2-r) := by field_simp; ring
  have hsecond : 1-2*((1-r)/(2-r))=r/(2-r) := by field_simp; ring
  rw [ratio_eq_poly (le_of_lt (optPoint_props hr hr1).2)]
  unfold poly
  rw [hfirst, hsecond]
  have hns : n=(n-1)+1 := by omega
  conv_lhs => rw [show (1/(2-r))^n = (1/(2-r))^(n-1)*(1/(2-r)) by conv_lhs => rw [hns]; rw [pow_succ], show (r/(2-r))^n = (r/(2-r))^(n-1)*(r/(2-r)) by conv_lhs => rw [hns]; rw [pow_succ]]
  rw [div_pow, one_pow, div_pow, hroot]
  have hn1 : (n:ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast (show 1<n by omega)))
  have hn2 : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

lemma ratio_strict_max {n : ℕ} {r : ℝ} (hn : 2≤n) (hr : 0<r) (hr1 : r<1)
    (hroot : r^(n-1) = (n:ℝ)/((n:ℝ)+1)) (t : ℝ) (ht0 : 0≤t)
    (hne : t ≠ (1-r)/(2-r)) : ratio n t < ratio n ((1-r)/(2-r)) := by
  let z := (1-r)/(2-r)
  have hz0 : 0 < z := (optPoint_props hr hr1).1
  have hz1 : z < 1/2 := (optPoint_props hr hr1).2
  have hd : Differentiable ℝ (poly n) := fun x => (poly_hasDerivAt n x).differentiableAt
  have hn1 : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hb : ∀ s ∈ Ico 0 z, poly n s < poly n z := by
    have hm : StrictMonoOn (poly n) (Icc 0 z) := strictMonoOn_of_deriv_pos (convex_Icc 0 z) hd.continuous.continuousOn (by
      intro x hx
      rw [interior_Icc] at hx
      rw [(poly_hasDerivAt n x).deriv]
      exact slope_before_strict hn hr hr1 hroot (le_of_lt hx.1) hx.2)
    intro s hs
    exact hm ⟨hs.1, le_of_lt hs.2⟩ ⟨le_of_lt hz0, le_rfl⟩ hs.2
  have ha : ∀ s ∈ Ioc z (1/2:ℝ), poly n s < poly n z := by
    have hm : StrictAntiOn (poly n) (Icc z (1/2:ℝ)) := strictAntiOn_of_deriv_neg (convex_Icc z (1/2:ℝ)) hd.continuous.continuousOn (by
      intro x hx
      rw [interior_Icc] at hx
      rw [(poly_hasDerivAt n x).deriv]
      exact slope_after_strict hn hr hr1 hroot hx.1 (le_of_lt hx.2))
    intro s hs
    exact hm ⟨le_rfl, le_of_lt hz1⟩ ⟨le_of_lt hs.1, hs.2⟩ hs.1
  change ratio n t < ratio n z
  by_cases ht : t ≤ 1/2
  · rw [ratio_eq_poly ht, ratio_eq_poly (le_of_lt hz1)]
    apply (div_lt_div_iff_of_pos_right hn1).2
    by_cases htz : t < z
    · exact hb t ⟨ht0, htz⟩
    · exact ha t ⟨lt_of_le_of_ne (le_of_not_gt htz) (Ne.symm hne), ht⟩
  · have hth : (1/2:ℝ) ≤ t := le_of_not_ge ht
    have h₁ : max (1-t) 0 ≤ (1/2:ℝ) := max_le (by linarith) (by linarith)
    have hp := pow_le_pow_left₀ (le_max_right (1-t) 0) h₁ n
    calc
      ratio n t ≤ ratio n (1/2) := by
        unfold ratio
        rw [max_eq_right (by linarith : 1-2*t≤0)]
        norm_num
        rw [zero_pow (by omega : n≠0)]
        apply (div_le_div_iff_of_pos_right hn1).2
        nlinarith [mul_le_mul_of_nonneg_left hp (show 0≤2*(n:ℝ) by positivity)]
      _ < ratio n z := by
        rw [ratio_eq_poly le_rfl, ratio_eq_poly (le_of_lt hz1)]
        exact (div_lt_div_iff_of_pos_right hn1).2 (ha _ ⟨hz1, le_rfl⟩)

#print axioms ratio_max
#print axioms ratio_opt_value
#print axioms ratio_strict_max
#print axioms root_exists

end
end ShadowSimplex
