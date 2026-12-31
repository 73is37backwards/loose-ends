module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

/-- A cubic Taylor lower bound on the exponential. -/
theorem reserve_cubic_le_exp {x : ℝ} (hx : 0≤x) : x^3/6≤Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ] at h
  nlinarith [sq_nonneg x]

/-- A scalar estimate turning deterministic potential into simultaneous
linear quotas, with explicit sufficiently-large hypotheses. -/
theorem reserve_quota_bound {n a c : ℝ} (hn : 0<n) (_ha : 0<a)
    (ha1 : a≤1) (hc : 0<c) (r m : ℕ)
    (hre : 2*c*n≤(r:ℝ)*a) (hcube : 6<c^3*n)
    (hpot : (1/2:ℝ)^m≤(1-a)^r*n^2) :
    c*n<(m:ℝ) := by
  have hpow : (1-a)^r≤Real.exp (-(r:ℝ)*a) := by
    rw [show -(r:ℝ)*a = (r:ℝ)*(-a) by ring,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith)
    linarith [Real.add_one_le_exp (-a)]
  have hpot' : (1/2:ℝ)^m ≤ Real.exp (-(2*c*n))*n^2 := by
    calc
      _ ≤ (1-a)^r*n^2 := hpot
      _ ≤ Real.exp (-(r:ℝ)*a)*n^2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith : -(r:ℝ)*a≤ -(2*c*n))) (sq_nonneg _)
  have hbig : n^2<Real.exp (c*n) := by
    have hh := mul_lt_mul_of_pos_right hcube (show 0<n^2 by positivity)
    have h1 : n^2 < (c*n)^3/6 := by nlinarith
    exact h1.trans_le (reserve_cubic_le_exp (by positivity))
  have hlt : Real.exp (-(2*c*n))*n^2 < Real.exp (-(c*n)) := by
    calc
      _ < Real.exp (-(2*c*n))*Real.exp (c*n) :=
        mul_lt_mul_of_pos_left hbig (Real.exp_pos _)
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hmexp : Real.exp (-(m:ℝ))≤(1/2:ℝ)^m := by
    rw [show -(m:ℝ)=(m:ℝ)*(-1) by ring,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg]
    have h := Real.exp_one_gt_two
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hh := hmexp.trans_lt (hpot'.trans_lt hlt)
  have hlast := Real.exp_lt_exp.mp hh
  linarith

end DenseCyclicSums
