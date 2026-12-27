module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic

@[expose] public section

namespace BalancedBeta

open Real

/-- Published prime-interval theorem: C. Axler, *Integers* 18 (2018), A52, Theorem 4,
second assertion (also EZŽ, arXiv:2609.23128v5 Proposition 6.1).
This is an explicit hypothesis, not a Lean axiom. -/
def Axler : Prop := ∀ x : ℝ, 1 < x →
  ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x*(1+198.2/(log x)^4)

private theorem log384_eq : log (384 : ℝ) = log 3+7*log 2 := by
  rw [show (384 : ℝ) = 3*2^7 by norm_num,Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
    (by norm_num : ((2 : ℝ)^7) ≠ 0),Real.log_pow]
  norm_num

private theorem log397_lower : (5.9 : ℝ) < log 397 := by
  have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 384) (by norm_num : (384 : ℝ) ≤ 397)
  rw [log384_eq] at hh
  linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]

private theorem log46449_lower : (6.14 : ℝ) < log 464.49 := by
  have hh := Real.lt_log_one_add_of_pos (show (0 : ℝ) < 464.49/384-1 by norm_num)
  rw [show (1 : ℝ)+(464.49/384-1)=464.49/384 by ring,
    Real.log_div (by norm_num : (464.49 : ℝ) ≠ 0) (by norm_num : (384 : ℝ) ≠ 0),log384_eq] at hh
  norm_num at hh
  linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]

/-- The two comparison primes for the large-parameter range, derived from Axler's
published theorem using rational-certified logarithmic inequalities. -/
theorem axler_pair (hA : Axler) {R : ℕ} (hR : 397 ≤ R) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ R < p ∧ p < q ∧ (q : ℝ) ≤ 4*(R : ℝ)/3 := by
  have hRR : (397 : ℝ) ≤ R := by exact_mod_cast hR
  have hRp : 0 < (R : ℝ) := by linarith
  obtain ⟨p,hp,hpR,hpupper⟩ := hA (R : ℝ) (by linarith)
  obtain ⟨q,hq,hqR,hqupper⟩ := hA (1.17*(R : ℝ)) (by linarith)
  have hlogR : (5.9 : ℝ) ≤ log (R : ℝ) := log397_lower.le.trans
    (Real.log_le_log (by norm_num) hRR)
  have hlogQ : (6.14 : ℝ) ≤ log (1.17*(R : ℝ)) := log46449_lower.le.trans
    (Real.log_le_log (by norm_num) (by linarith))
  have hpcoef : 1+198.2/(log (R : ℝ))^4 < 1.17 := by
    have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5.9) hlogR 4
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 198.2)
      (by norm_num : (0 : ℝ) < 5.9^4) hl
    have hnum : (1 : ℝ)+198.2/5.9^4 < 1.17 := by norm_num
    linarith
  have hqcoef : (1.17 : ℝ)*(1+198.2/(log (1.17*(R : ℝ)))^4) < 4/3 := by
    have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.14) hlogQ 4
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 198.2)
      (by norm_num : (0 : ℝ) < 6.14^4) hl
    have hnum : (1.17 : ℝ)*(1+198.2/6.14^4) < 4/3 := by norm_num
    linarith
  have hp' : (p : ℝ) < 1.17*(R : ℝ) := by
    have hh := mul_lt_mul_of_pos_left hpcoef hRp
    nlinarith only [hh,hpupper]
  have hq' : (q : ℝ) ≤ 4*(R : ℝ)/3 := by
    have hh := mul_lt_mul_of_pos_right hqcoef hRp
    nlinarith only [hh,hqupper]
  exact ⟨p,q,hp,hq,by exact_mod_cast hpR,by exact_mod_cast (hp'.trans hqR),hq'⟩

/-- If a power of a base `p` greater than `R` lies above `k ≥ p²` and below `R⁴`,
its positive integral exponent must be exactly three. -/
private theorem cube_exponent {R p k M : ℝ} {s : ℕ} (hR : 1 ≤ R) (hpR : R < p)
    (hp2 : p^2 < k) (hlo : k < p^s) (hhi : p^s ≤ M) (hM : M < R^4) : s = 3 := by
  have hp1 : 1 ≤ p := by linarith
  have hslow : 3 ≤ s := by
    by_contra! h
    have hh := pow_le_pow_right₀ hp1 (show s ≤ 2 by omega)
    linarith
  have hshi : s < 4 := by
    by_contra! h
    have hh := pow_le_pow_right₀ hp1 h
    have hpp := pow_lt_pow_left₀ hpR (by linarith : 0 ≤ R) (by decide : (4 : ℕ) ≠ 0)
    linarith
  omega

/-- Two localized distinct bases in `(R,4R/3]` force `k > R⁴/2` in the large-radius
branch. Primality itself is not needed for this elementary cube-spacing contradiction;
it suffices that the two bases are distinct integers. -/
theorem beta_large_k_lower_from_pair {R k M p q s t : ℕ} (hR : 24 ≤ R)
    (hk : 2*R*(R+2) ≤ k) (hpR : R < p) (hpq : p < q) (hqR : (q : ℝ) ≤ 4*(R : ℝ)/3)
    (hwidth : ((M : ℝ)-k)^2 ≤ 9*((R : ℝ)-1)*k)
    (hps1 : (k : ℝ) < (p : ℝ)^s) (hps2 : (p : ℝ)^s ≤ M)
    (hqt1 : (k : ℝ) < (q : ℝ)^t) (hqt2 : (q : ℝ)^t ≤ M) : (R : ℝ)^4/2 < k := by
  have hRR : (24 : ℝ) ≤ R := by exact_mod_cast hR
  have hRp : 0 < (R : ℝ) := by linarith
  have hkR : 2*(R : ℝ)*((R : ℝ)+2) ≤ k := by exact_mod_cast hk
  have hpRR : (R : ℝ) < p := by exact_mod_cast hpR
  have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
  have hqp : (p : ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q by omega)
  have hpp : 0 < (p : ℝ) := by linarith
  have hqq : 0 < (q : ℝ) := by linarith
  have hkpos : 0 < (k : ℝ) := by
    have hh := mul_pos hRp (show 0 < (R : ℝ)+2 by linarith)
    linarith [hkR]
  have hMpos : 0 < (M : ℝ) := hkpos.trans (hps1.trans_le hps2)
  have hcoeff : 9*((R : ℝ)-1) < k := by
    nlinarith only [hkR,hRR,mul_nonneg (show 0≤(R : ℝ)-24 by linarith) hRp.le]
  have hwidth2 : ((M : ℝ)-k)^2 < (k : ℝ)^2 := by
    exact hwidth.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right hcoeff hkpos])
  have hMlt : (M : ℝ) < 2*(k : ℝ) := by
    by_contra! hh
    have hcontr := mul_nonneg (show 0 ≤ (M : ℝ)-2*k by linarith) hMpos.le
    nlinarith only [hwidth2,hcontr]
  by_contra! hbad
  have hMpow : (M : ℝ) < (R : ℝ)^4 := by linarith
  have hq2 : (q : ℝ)^2 < k := by
    have hq2' := pow_le_pow_left₀ hqq.le hqR 2
    nlinarith only [hq2',hkR,hRp]
  have hp2 : (p : ℝ)^2 < k := (pow_lt_pow_left₀ hpqR hpp.le (by decide : (2 : ℕ) ≠ 0)).trans hq2
  have hs : s=3 := cube_exponent (by linarith : 1 ≤ (R : ℝ)) hpRR hp2 hps1 hps2 hMpow
  have ht : t=3 := cube_exponent (by linarith : 1 ≤ (R : ℝ)) (hpRR.trans hpqR) hq2 hqt1 hqt2 hMpow
  subst s t
  have hgap : 3*(p : ℝ)^2 < (q : ℝ)^3-(p : ℝ)^3 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (p : ℝ)+1 by linarith) hqp 3
    nlinarith only [hh,hpp]
  have hgapM : 3*(p : ℝ)^2 < (M : ℝ)-k := by linarith only [hgap,hqt2,hps1]
  have hgapSq : 9*(p : ℝ)^4 < ((M : ℝ)-k)^2 := by
    have hh := pow_lt_pow_left₀ hgapM (show 0 ≤ 3*(p : ℝ)^2 by positivity) (by decide : (2 : ℕ) ≠ 0)
    nlinarith only [hh]
  have hwidthT : ((M : ℝ)-k)^2 < 9*(p : ℝ)^4 := by
    have hRrpos : 0 < (R : ℝ)-1 := by linarith
    calc
      _ ≤ 9*((R : ℝ)-1)*k := hwidth
      _ < 9*((R : ℝ)-1)*(p : ℝ)^3 := mul_lt_mul_of_pos_left hps1 (by positivity)
      _ < _ := by
        have hh := mul_lt_mul_of_pos_right (show (R : ℝ)-1 < p by linarith) (show 0 < (p : ℝ)^3 by positivity)
        nlinarith only [hh]
  exact (not_lt_of_ge hwidthT.le) hgapSq

#print axioms axler_pair
#print axioms beta_large_k_lower_from_pair

end BalancedBeta
