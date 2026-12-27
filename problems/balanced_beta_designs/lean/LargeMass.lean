module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

@[expose] public section

namespace BalancedBeta

open Real

private theorem log24_eq : log (24 : ℝ) = log 3+3*log 2 := by
  rw [show (24 : ℝ) = 3*2^3 by norm_num,Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
    (by norm_num : ((2 : ℝ)^3) ≠ 0),Real.log_pow]
  norm_num

private theorem log24_lower : (3 : ℝ) < log 24 := by
  rw [log24_eq]
  linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]

private theorem log24_upper : log (24 : ℝ) < 4 := by
  rw [log24_eq]
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]

/-- The upper reciprocal-mass expression for `R ≥ 24` is strictly below `7R/5`. -/
theorem large_mass_upper_numeric (R : ℝ) (hR : 24 ≤ R) :
    R+sqrt R/4+0.75+0.5*log (9000*log R) < (7/5 : ℝ)*R := by
  have hRp : 0 < R := by linarith
  have hlogRp : 0 < log R := Real.log_pos (by linarith)
  have hsqrt : sqrt R ≤ R/4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ R-16 by linarith) hRp.le]
  have hlogR : log R ≤ 3+R/24 := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < R/24 by positivity)
    rw [Real.log_div hRp.ne' (by norm_num : (24 : ℝ) ≠ 0)] at hl
    linarith [log24_upper]
  have h9000 : log (9000 : ℝ) < 10 := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 9000)
      (show (9000 : ℝ) ≤ 2^14 by norm_num)
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_lt_d9]
  have hloglogR := Real.log_le_sub_one_of_pos hlogRp
  rw [Real.log_mul (by norm_num : (9000 : ℝ) ≠ 0) hlogRp.ne']
  linarith

/-- The complete final large-`R` mass contradiction.  The integer product bound is the one
from the quotient radial eigenvalue factorization; the two mass bounds are separate inputs
proved by the common exponent and counting arguments. -/
theorem beta_large_mass_contradiction {R k M F : ℕ} {S : ℝ}
    (hR : 24 ≤ R) (hk : (R : ℝ)^4/2 < k) (hM : k < M)
    (hwidth : ((M : ℝ)-k)^2 ≤ 9*((R : ℝ)-1)*k) (hF : 0 < F)
    (hprod : k^R*(k-4*(R-1)+1)^(R-1) ≤ F*((R-1).factorial*R.factorial))
    (hmass1 : log (F : ℝ) ≤ S*log (M : ℝ))
    (hmass2 : S ≤ (R : ℝ)+sqrt (R : ℝ)/4+0.75+0.5*log (9000*log (R : ℝ))) : False := by
  let r := R-1
  let h := log (k : ℝ)
  let x := (4*(r : ℝ)-1)/(k : ℝ)
  have hRR : (24 : ℝ) ≤ R := by exact_mod_cast hR
  have hRp : 0 < (R : ℝ) := by linarith
  have hrR : (r : ℝ) = (R : ℝ)-1 := by dsimp [r]; rw [Nat.cast_sub (by omega : 1 ≤ R)]; norm_num
  have hrp : 0 < (r : ℝ) := by linarith
  have hrle : (r : ℝ) ≤ R := by linarith
  have hR3 : (18 : ℝ) ≤ (R : ℝ)^3 :=
    (by norm_num : (18 : ℝ) ≤ 24^3).trans (pow_le_pow_left₀ (by norm_num) hRR _)
  have hR4 : 18*(R : ℝ) ≤ (R : ℝ)^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR3) hRp.le]
  have hkp : 0 < (k : ℝ) := by linarith
  have hk4r : 4*(r : ℝ) ≤ k := by linarith
  have hk4rN : 4*r ≤ k := by exact_mod_cast hk4r
  have hMp : 0 < (M : ℝ) := by
    have hh : (k : ℝ) < M := by exact_mod_cast hM
    linarith
  have hFp : 0 < (F : ℝ) := by exact_mod_cast hF
  have hlogR : 3 < log (R : ℝ) := log24_lower.trans_le (Real.log_le_log (by norm_num) hRR)
  have hlogR4 : 4*log (2 : ℝ) ≤ log (R : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show (16 : ℝ) ≤ R by linarith)
    rw [show (16 : ℝ) = 2^4 by norm_num,Real.log_pow] at hh
    norm_num at hh
    exact hh
  have hhL : (15/4 : ℝ)*log (R : ℝ) < h := by
    have hl := Real.log_lt_log (show (0 : ℝ) < (R : ℝ)^4/2 by positivity) hk
    rw [Real.log_div (by positivity : (R : ℝ)^4 ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),Real.log_pow] at hl
    norm_num at hl
    change _ < log (k : ℝ)
    linarith
  have hh11 : 11 < h := by linarith
  have hxpos : 0 < x := by dsimp [x]; exact div_pos (by linarith) hkp
  have hxUpper : x < 8/(R : ℝ)^3 := by
    calc
      x ≤ (4*(R : ℝ))/(k : ℝ) := div_le_div_of_nonneg_right (by linarith) hkp.le
      _ < (4*(R : ℝ))/((R : ℝ)^4/2) := div_lt_div_of_pos_left (by positivity) (by positivity) hk
      _ = _ := by field_simp; ring
  have hxhalf : x < 1/2 := by
    exact hxUpper.trans_le ((div_le_iff₀ (by positivity : (0 : ℝ) < (R : ℝ)^3)).mpr (by linarith))
  have h1x : 0 < 1-x := by linarith
  have hxterm : (r : ℝ)*x < 8/(R : ℝ)^2 := by
    calc
      _ ≤ (R : ℝ)*x := mul_le_mul_of_nonneg_right hrle hxpos.le
      _ < (R : ℝ)*(8/(R : ℝ)^3) := mul_lt_mul_of_pos_left hxUpper hRp
      _ = _ := by field_simp
  have hlogx : -2*x ≤ log (1-x) := by
    have hu : 1/(1-x) ≤ 1+2*x := (div_le_iff₀ h1x).mpr (by
      nlinarith only [mul_nonneg hxpos.le (show 0 ≤ 1-2*x by linarith)])
    have hl := Real.one_sub_inv_le_log_of_pos h1x
    rw [←one_div] at hl
    linarith
  have hlogxpart : -16/(R : ℝ)^2 < (r : ℝ)*log (1-x) := by
    have hl := mul_le_mul_of_nonneg_left hlogx hrp.le
    calc
      _ = -2*(8/(R : ℝ)^2) := by ring
      _ < -2*((r : ℝ)*x) := mul_lt_mul_of_neg_left hxterm (by norm_num)
      _ = (r : ℝ)*(-2*x) := by ring
      _ ≤ _ := hl
  have hbase : ((k-4*r+1 : ℕ) : ℝ) = (k : ℝ)*(1-x) := by
    push_cast [Nat.cast_sub hk4rN]
    dsimp [x]
    field_simp
    ring
  have hfactN : r.factorial*R.factorial ≤ R^(r+R) := by
    have hrleN : r ≤ R := by dsimp [r]; omega
    calc
      _ ≤ r^r*R^R := Nat.mul_le_mul (Nat.factorial_le_pow _) (Nat.factorial_le_pow _)
      _ ≤ R^r*R^R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hrleN _)
      _ = _ := by rw [pow_add]
  have hfactp : 0 < ((r.factorial*R.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hfactLog := Real.log_le_log hfactp (show ((r.factorial*R.factorial : ℕ) : ℝ) ≤ (R : ℝ)^(r+R) by exact_mod_cast hfactN)
  rw [Real.log_pow] at hfactLog
  push_cast at hfactLog
  have hprodR : (k : ℝ)^R*((k : ℝ)*(1-x))^r ≤ (F : ℝ)*((r.factorial*R.factorial : ℕ) : ℝ) := by
    rw [← hbase]
    exact_mod_cast hprod
  have hlogProd := Real.log_le_log (show 0 < (k : ℝ)^R*((k : ℝ)*(1-x))^r by positivity) hprodR
  rw [Real.log_mul (by positivity : (k : ℝ)^R ≠ 0) (by positivity : ((k : ℝ)*(1-x))^r ≠ 0),
    Real.log_pow,Real.log_pow,Real.log_mul hkp.ne' h1x.ne',Real.log_mul hFp.ne' hfactp.ne'] at hlogProd
  push_cast at hlogProd
  have hlogLower : (2*(R : ℝ)-1)*(h-log (R : ℝ))+(r : ℝ)*log (1-x) ≤ log (F : ℝ) := by
    rw [hrR] at hlogProd hfactLog
    dsimp [h]
    rw [hrR]
    nlinarith only [hlogProd,hfactLog]
  have hnonprinc : (2*(R : ℝ)-1)*(11/15*h) < (2*(R : ℝ)-1)*(h-log (R : ℝ)) := by
    exact mul_lt_mul_of_pos_left (by linarith [hhL]) (by linarith)
  have hPhiLower : (2*(R : ℝ)-1)*(11/15*h)-16/(R : ℝ)^2 < log (F : ℝ) := by
    calc
      _ = (2*(R : ℝ)-1)*(11/15*h)+(-16/(R : ℝ)^2) := by ring
      _ < (2*(R : ℝ)-1)*(h-log (R : ℝ))+(r : ℝ)*log (1-x) := add_lt_add hnonprinc hlogxpart
      _ ≤ _ := hlogLower
  have hR4' : 9*(r : ℝ)*(R : ℝ)^2 ≤ (R : ℝ)^4/2 := by
    have h1 := mul_le_mul_of_nonneg_right hrle (show 0 ≤ 9*(R : ℝ)^2 by positivity)
    have h2 := mul_nonneg (show 0 ≤ (R : ℝ)-18 by linarith) (show 0 ≤ (R : ℝ)^3 by positivity)
    nlinarith only [h1,h2]
  have hcoef : 9*(r : ℝ) ≤ (k : ℝ)/(R : ℝ)^2 :=
    (le_div_iff₀ (by positivity)).mpr (hR4'.trans hk.le)
  have hgap2 : ((M : ℝ)-k)^2 ≤ ((k : ℝ)/(R : ℝ))^2 := by
    rw [← hrR] at hwidth
    calc
      _ ≤ 9*(r : ℝ)*k := hwidth
      _ ≤ ((k : ℝ)/(R : ℝ)^2)*k := mul_le_mul_of_nonneg_right hcoef hkp.le
      _ = _ := by field_simp
  have hgap : (M : ℝ)-k ≤ (k : ℝ)/(R : ℝ) := by
    by_contra! hh
    have hcontr := mul_pos (sub_pos.mpr hh) (show 0 < ((M : ℝ)-k)+(k : ℝ)/(R : ℝ) by
      have : 0 < (k : ℝ)/(R : ℝ) := by positivity
      linarith)
    nlinarith only [hcontr,hgap2]
  have hgapRatio : ((M : ℝ)-k)/(k : ℝ) ≤ 1/(R : ℝ) := by
    calc
      _ ≤ ((k : ℝ)/(R : ℝ))/(k : ℝ) := div_le_div_of_nonneg_right hgap hkp.le
      _ = _ := by field_simp
  have hMlog : log (M : ℝ) ≤ h+1/(R : ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < (M : ℝ)/(k : ℝ) by positivity)
    rw [Real.log_div hMp.ne' hkp.ne'] at hl
    have he : (M : ℝ)/k-1 = ((M : ℝ)-k)/k := by field_simp
    rw [he] at hl
    dsimp [h]
    linarith
  have hMgt : 1 < (M : ℝ) := by
    have hh : (k : ℝ) < M := by exact_mod_cast hM
    linarith
  have hlogMpos : 0 < log (M : ℝ) := Real.log_pos hMgt
  have hSsmall := hmass2.trans_lt (large_mass_upper_numeric (R : ℝ) hRR)
  have hPhiUpper : log (F : ℝ) < (7/5 : ℝ)*(R : ℝ)*h+7/5 := calc
    _ ≤ S*log (M : ℝ) := hmass1
    _ < (7/5 : ℝ)*(R : ℝ)*log (M : ℝ) := mul_lt_mul_of_pos_right hSsmall hlogMpos
    _ ≤ (7/5 : ℝ)*(R : ℝ)*(h+1/(R : ℝ)) := mul_le_mul_of_nonneg_left hMlog (by positivity)
    _ = _ := by field_simp
  have hsmall : 16/(R : ℝ)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hRR,mul_nonneg (show 0≤(R : ℝ)-4 by linarith) (show 0≤(R : ℝ)+4 by positivity)])
  have hlargeDiff : (7/5 : ℝ)*(R : ℝ)*h+7/5 ≤ (2*(R : ℝ)-1)*(11/15*h)-16/(R : ℝ)^2 := by
    have hh := mul_nonneg (show 0 ≤ (R : ℝ)-24 by linarith) (show 0 ≤ h-11 by linarith)
    nlinarith only [hh,hRR,hh11,hsmall]
  linarith only [hPhiLower,hPhiUpper,hlargeDiff]

#print axioms large_mass_upper_numeric
#print axioms beta_large_mass_contradiction

end BalancedBeta
