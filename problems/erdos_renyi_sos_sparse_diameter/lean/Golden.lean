module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace ERSGolden

/-- The two elementary bounds on the positive golden-ratio conjugate. -/
theorem goldenR_pos : 0 < goldenR := by
  have hs : (Real.sqrt 5)^2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  unfold goldenR
  nlinarith

theorem goldenR_lt_one : goldenR < 1 := by
  have hs : (Real.sqrt 5)^2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  unfold goldenR
  nlinarith

theorem goldenR_sq : goldenR^2 + goldenR = 1 := by
  have hs : (Real.sqrt 5)^2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
  unfold goldenR
  nlinarith

theorem goldenR_cube : goldenR^3 = 2*goldenR-1 := by
  calc
    goldenR^3 = goldenR*goldenR^2 := by ring
    _ = goldenR*(1-goldenR) := by rw [show goldenR^2 = 1-goldenR by linarith [goldenR_sq]]
    _ = _ := by nlinarith [goldenR_sq]

theorem goldenR_four : goldenR^4 = 2-3*goldenR := by
  calc
    goldenR^4 = goldenR*goldenR^3 := by ring
    _ = goldenR*(2*goldenR-1) := by rw [goldenR_cube]
    _ = _ := by nlinarith [goldenR_sq]

theorem goldenR_five : goldenR^5 = 5*goldenR-3 := by
  calc
    goldenR^5 = goldenR*goldenR^4 := by ring
    _ = goldenR*(2-3*goldenR) := by rw [goldenR_four]
    _ = _ := by nlinarith [goldenR_sq]

theorem goldenConstant_mul : 2*goldenR^5*goldenConstant = 1 := by
  rw [goldenR_five]
  have hs : (Real.sqrt 5)^2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
  unfold goldenConstant goldenR
  nlinarith

theorem goldenConstant_gt_one : 1 < goldenConstant := by
  unfold goldenConstant
  linarith [Real.sqrt_nonneg (5:ℝ)]

theorem goldenConstant_pos : 0 < goldenConstant := lt_trans (by norm_num) goldenConstant_gt_one

theorem goldenConstant_eq_inv : goldenConstant = 1/(2*goldenR^5) := by
  apply (eq_div_iff (by positivity [goldenR_pos] : (2*goldenR^5:ℝ) ≠ 0)).2
  rw [mul_comm]
  exact goldenConstant_mul

/-- Exact factorization establishing the optimum of the one-variable polynomial. -/
theorem golden_factor (x : ℝ) :
    goldenR^5*(1+x)-x^2*(1-x) = (x-goldenR)^2*(x+goldenR^3) := by
  calc
    _ = (x-goldenR)^2*(x+goldenR^3) +
        (goldenR^2+goldenR-1)*(goldenR^3*x+goldenR^2*x-goldenR*x^2+x^2) := by ring
    _ = _ := by rw [goldenR_sq]; ring

/-- Optimal pointwise bound under a cap on total normalized degree. -/
theorem golden_pointwise (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1) :
    x^2*y ≤ goldenR^5*(2*x+y) := by
  have hr5 : 0 ≤ goldenR^5 := by positivity [goldenR_pos]
  have hf : 0 ≤ goldenR^5*(1+x)-x^2*(1-x) := by
    rw [golden_factor]
    positivity [goldenR_pos]
  by_cases h : x^2 ≤ goldenR^5
  · have hm := mul_le_mul_of_nonneg_right h hy
    have hh := mul_nonneg hr5 hx
    nlinarith
  · have hh : 0 ≤ x^2-goldenR^5 := sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))
    have hm := mul_le_mul_of_nonneg_right (show y ≤ 1-x by linarith) hh
    nlinarith

/-- Pointwise bound for actual integral cross and internal degrees. -/
theorem golden_scaled (a b k : ℕ) (hab : a+b ≤ k) :
    (b:ℝ)*(a:ℝ)^2 ≤ 2*goldenR^5*(k:ℝ)^2*((a:ℝ)+(b:ℝ)/2) := by
  by_cases hz : k=0
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [hz,ha,hb]
  have hk : (0:ℝ)<k := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have hxy : (a:ℝ)/(k:ℝ)+(b:ℝ)/(k:ℝ) ≤ 1 := by
    rw [← add_div, div_le_iff₀ hk, one_mul]
    exact_mod_cast hab
  have h := golden_pointwise ((a:ℝ)/(k:ℝ)) ((b:ℝ)/(k:ℝ))
    (by positivity) (by positivity) hxy
  calc
    (b:ℝ)*(a:ℝ)^2 = (((a:ℝ)/(k:ℝ))^2*((b:ℝ)/(k:ℝ)))*(k:ℝ)^3 := by
      field_simp [hk.ne']
    _ ≤ (goldenR^5*(2*((a:ℝ)/(k:ℝ))+(b:ℝ)/(k:ℝ)))*(k:ℝ)^3 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp [hk.ne']

/-- Useful identities for the sharp diameter-three family. -/
theorem goldenR_inv_add : 1 + 1/goldenR = 1/goldenR^2 := by
  field_simp [goldenR_pos.ne']
  linarith [goldenR_sq]

theorem goldenR_two_sq_cube : 2*goldenR^2+goldenR^3=1 := by
  linarith [goldenR_sq,goldenR_cube]

theorem golden_sharp_ratio :
    (1/goldenR+1/2)*(1+1/goldenR)^2/(1/goldenR)^2 = goldenConstant := by
  rw [goldenR_inv_add, goldenConstant_eq_inv]
  field_simp [goldenR_pos.ne']
  nlinarith [goldenR_two_sq_cube]

theorem golden_sharp_order : (1/goldenR)/(1+1/goldenR)^2 = goldenR^3 := by
  rw [goldenR_inv_add]
  field_simp [goldenR_pos.ne']

end ERSGolden
