module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic

@[expose] public section

namespace BalancedBeta

open Real

noncomputable section

/-- The modified logarithmic height of a prime in the Laurent estimate. -/
def laurentHeight (p : ℕ) : ℝ := max 1 (log p)

/-- The parameter `B` in the prime specialization of Laurent's two-logarithm bound. -/
def laurentB (p q s t : ℕ) : ℝ := (t : ℝ)/laurentHeight p + (s : ℝ)/laurentHeight q

/-- We use the row `m = 10` of the Laurent estimate. -/
def laurentH (p q s t : ℕ) : ℝ := max (log (laurentB p q s t) + 0.38) 10

/-- Published analytic input: Laurent, Corollary 2 and Table 1, prime specialization
as stated in EZŽ, arXiv:2609.23128v5 Proposition 6.2, with `(m,C₂)=(10,25.2)`.
It is an explicit hypothesis, not a Lean axiom or an assertion proved in this module. -/
def Laurent : Prop := ∀ p q s t : ℕ, p.Prime → q.Prime → p ≠ q → 0 < s → 0 < t →
  -(25.2 : ℝ) * (laurentH p q s t)^2 * laurentHeight p * laurentHeight q ≤
    log |(s : ℝ)*log p-(t : ℝ)*log q|

private theorem height_ge_one (p : ℕ) : 1 ≤ laurentHeight p := le_max_left _ _
private theorem height_pos (p : ℕ) : 0 < laurentHeight p := lt_of_lt_of_le zero_lt_one (height_ge_one p)

private theorem log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private theorem height_eq_log {p : ℕ} (hp : 3 ≤ p) : laurentHeight p = log p := by
  have h0 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h0
  exact max_eq_right (by linarith [Real.log_three_gt_d9])

private theorem height_two : laurentHeight 2 = 1 := by
  change max (1 : ℝ) (log (2 : ℝ)) = 1
  exact max_eq_left (by linarith [Real.log_two_lt_d9])

private theorem log_height_lower {p : ℕ} (hp : p.Prime) :
    (0.6931 : ℝ)*laurentHeight p ≤ log p := by
  by_cases hp2 : p = 2
  · subst p
    rw [height_two]
    change (0.6931 : ℝ)*1 ≤ log 2
    linarith [Real.log_two_gt_d9]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rw [height_eq_log hp3]
    nlinarith [log_prime_pos hp]

private theorem height_le_three_halves {p : ℕ} (hp : p.Prime) :
    laurentHeight p ≤ (3/2 : ℝ)*log p := by
  have HH := log_height_lower hp
  have h0 := height_pos p
  linarith

/-- Elementary estimate needed to force Laurent's parameter to use its floor `10`. -/
private theorem exp_scale (H : ℝ) (hH : 10 ≤ H) :
    128*H^2 < exp (H-0.38) := by
  have hE : (12800 : ℝ) < exp 9.62 := by
    have h9 : (2.718 : ℝ)^9 < exp 9 := by
      calc
        _ < (exp 1)^9 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
        _ = exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    have h62 : (1.62 : ℝ) ≤ exp 0.62 := by linarith [Real.add_one_le_exp (0.62 : ℝ)]
    calc
      _ < (2.718 : ℝ)^9 * 1.62 := by norm_num
      _ < exp 9 * 1.62 := mul_lt_mul_of_pos_right h9 (by norm_num)
      _ ≤ exp 9 * exp 0.62 := mul_le_mul_of_nonneg_left h62 (Real.exp_pos _).le
      _ = exp 9.62 := by rw [← Real.exp_add]; norm_num
  have hgrow : (H/10)^2 ≤ exp (H-10) := by
    have hhalf : H/10 ≤ exp ((H-10)/2) := by linarith [Real.add_one_le_exp ((H-10)/2)]
    calc
      _ ≤ (exp ((H-10)/2))^2 := pow_le_pow_left₀ (by linarith) hhalf _
      _ = exp (H-10) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc
    _ = (12800 : ℝ)*(H/10)^2 := by ring
    _ < exp 9.62*(H/10)^2 := mul_lt_mul_of_pos_right hE (by positivity)
    _ ≤ exp 9.62*exp (H-10) := mul_le_mul_of_nonneg_left hgrow (Real.exp_pos _).le
    _ = exp (H-0.38) := by rw [← Real.exp_add]; congr 1; ring

/-- If a positive width obeys a squared-gap bound with `C ≤ k`, its upper endpoint is
at most twice its lower endpoint. -/
private theorem width_upper {k M C : ℝ} (hk : 0 < k) (hCk : C ≤ k)
    (hwidth : (M-k)^2 ≤ C*k) : M ≤ 2*k := by
  have hsq := hwidth.trans (mul_le_mul_of_nonneg_right hCk hk.le)
  by_contra! h
  have hh : 0 < (M-2*k)*M := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Uniform two-logarithm reduction for two distinct prime powers in a short interval.
All of the analytic deduction after `Laurent` is proved here. The gap hypothesis is squared
to avoid square roots and to cover all three ranges by the same proof. -/
theorem laurent_local_cap (hL : Laurent) {p q s t : ℕ} {k M C : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hs : 0 < s) (ht : 0 < t)
    (hk : 1 ≤ k) (hC : 0 < C) (hM : M ≤ 2*k)
    (hwidth : (M-k)^2 ≤ C*k)
    (hlogC : log C+1 ≤ 7*laurentHeight p*laurentHeight q)
    (hps1 : k < (p : ℝ)^s) (hps2 : (p : ℝ)^s ≤ M)
    (hqt1 : k < (q : ℝ)^t) (hqt2 : (q : ℝ)^t ≤ M) :
    (s : ℝ)*log p < log C+1+5040*laurentHeight p*laurentHeight q := by
  let lp := laurentHeight p
  let lq := laurentHeight q
  let L := lp*lq
  let B := laurentB p q s t
  let H := laurentH p q s t
  let h := log k
  let d := |(s : ℝ)*log p-(t : ℝ)*log q|
  have hlp : 0 < lp := height_pos p
  have hlq : 0 < lq := height_pos q
  have hLpos : 0 < L := mul_pos hlp hlq
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hBpos : 0 < B := by
    change 0 < (t : ℝ)/lp+(s : ℝ)/lq
    positivity
  have hH : 10 ≤ H := le_max_right _ _
  have hkpos : 0 < k := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (hkpos.trans hps1) hps2
  have hplog1 : h < (s : ℝ)*log p := by simpa [h, Real.log_pow] using Real.log_lt_log hkpos hps1
  have hqlog1 : h < (t : ℝ)*log q := by simpa [h, Real.log_pow] using Real.log_lt_log hkpos hqt1
  have hplog2 : (s : ℝ)*log p ≤ log M := by
    simpa [Real.log_pow] using Real.log_le_log (hkpos.trans hps1) hps2
  have hqlog2 : (t : ℝ)*log q ≤ log M := by
    simpa [Real.log_pow] using Real.log_le_log (hkpos.trans hqt1) hqt2
  have hMlog : log M ≤ h+1 := by
    have hh := Real.log_le_log hMpos hM
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hkpos.ne'] at hh
    dsimp [h]
    linarith [Real.log_two_lt_d9]
  have hdpos : 0 < d := by
    apply abs_pos.mpr
    intro he
    have hh : log ((p : ℝ)^s) = log ((q : ℝ)^t) := by
      rw [Real.log_pow,Real.log_pow]
      linarith
    have hpeq := Real.log_injOn_pos (hkpos.trans hps1) (hkpos.trans hqt1) hh
    have hn : p^s = q^t := by exact_mod_cast hpeq
    exact hpq (hp.pow_inj' hq hs.ne' ht.ne' hn).1
  have hlogratio : log M-h ≤ (M-k)/k := by
    calc
      _ = log (M/k) := (Real.log_div hMpos.ne' hkpos.ne').symm
      _ ≤ M/k-1 := Real.log_le_sub_one_of_pos (div_pos hMpos hkpos)
      _ = _ := by field_simp
  have hdwidth : d < (M-k)/k := by
    apply abs_lt.mpr
    constructor <;> linarith
  have hdwidth0 : 0 ≤ (M-k)/k := hdpos.le.trans hdwidth.le
  have hdivsq : ((M-k)/k)^2 ≤ C/k := by
    calc
      _ = (M-k)^2/k^2 := by rw [div_pow]
      _ ≤ (C*k)/k^2 := div_le_div_of_nonneg_right hwidth (by positivity)
      _ = _ := by field_simp
  have hdsq : d^2 < C/k :=
    (pow_lt_pow_left₀ hdwidth hdpos.le (by decide : (2 : ℕ) ≠ 0)).trans_le hdivsq
  have hlogdsq := Real.log_lt_log (sq_pos_of_pos hdpos) hdsq
  rw [Real.log_pow,Real.log_div hC.ne' hkpos.ne'] at hlogdsq
  norm_num at hlogdsq
  have hLower : -(25.2 : ℝ)*H^2*lp*lq ≤ log d := hL p q s t hp hq hpq hs ht
  have hhBound : h < log C+50.4*H^2*L := by
    dsimp [h,L]
    nlinarith only [hLower,hlogdsq]
  have hsBound : (s : ℝ)*log p ≤ h+1 := hplog2.trans hMlog
  have htBound : (t : ℝ)*log q ≤ h+1 := hqlog2.trans hMlog
  have hhalfp : (s : ℝ)*lp ≤ (3/2 : ℝ)*(h+1) := calc
    _ ≤ (s : ℝ)*((3/2 : ℝ)*log p) := mul_le_mul_of_nonneg_left (height_le_three_halves hp) hsR.le
    _ = (3/2 : ℝ)*((s : ℝ)*log p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsBound (by norm_num)
  have hhalfq : (t : ℝ)*lq ≤ (3/2 : ℝ)*(h+1) := calc
    _ ≤ (t : ℝ)*((3/2 : ℝ)*log q) := mul_le_mul_of_nonneg_left (height_le_three_halves hq) htR.le
    _ = (3/2 : ℝ)*((t : ℝ)*log q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htBound (by norm_num)
  have hOneEq : lp = log p ∨ lq = log q := by
    by_cases h : 3 ≤ p
    · exact Or.inl (height_eq_log h)
    · have hp2 := hp.two_le
      have hq2 := hq.two_le
      exact Or.inr (height_eq_log (by omega))
  have hBL : B*L = (t : ℝ)*lq+(s : ℝ)*lp := by
    change ((t : ℝ)/lp+(s : ℝ)/lq)*(lp*lq) = _
    field_simp
  have hBbound : B*L ≤ (5/2 : ℝ)*(h+1) := by
    rw [hBL]
    rcases hOneEq with he | he
    · rw [← he] at hsBound
      linarith
    · rw [← he] at htBound
      linarith
  have hCbound : log C+1 ≤ 7*L := by simpa [L,lp,lq, mul_assoc] using hlogC
  have hHsq : 100 ≤ H^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ H-10 by linarith) (show 0 ≤ H+10 by linarith)]
  have hBlt : B < 128*H^2 := by
    have hh : B*L < (128*H^2)*L := by
      calc
        B*L ≤ (5/2 : ℝ)*(h+1) := hBbound
        _ < (5/2 : ℝ)*((7+50.4*H^2)*L) := by
          apply mul_lt_mul_of_pos_left _ (by norm_num)
          nlinarith only [hCbound,hhBound]
        _ = (17.5+126*H^2)*L := by ring
        _ ≤ 128*H^2*L := mul_le_mul_of_nonneg_right (by linarith) hLpos.le
    exact lt_of_mul_lt_mul_right hh hLpos.le
  have hHeq : H = 10 := by
    by_contra hne
    have hgt : 10 < H := lt_of_le_of_ne hH (Ne.symm hne)
    have he : H = log B+0.38 := by
      change max (log B+0.38) 10 = _
      have : 10 < log B+0.38 := by
        by_contra! hn
        have : H=10 := max_eq_right hn
        exact hne this
      exact max_eq_left this.le
    have hExp : exp (H-0.38) = B := by
      rw [he,add_sub_cancel_right,Real.exp_log hBpos]
    have hcontr := exp_scale H hH
    rw [hExp] at hcontr
    linarith
  rw [hHeq] at hhBound
  change (s : ℝ)*log p < log C+1+5040*lp*lq
  dsimp [L] at hhBound
  nlinarith only [hhBound,hsBound]

private theorem log_31_bound : log (31 : ℝ) < 3.435 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 31/32 by norm_num)
  rw [Real.log_div (by norm_num : (31 : ℝ) ≠ 0) (by norm_num : (32 : ℝ) ≠ 0)] at h
  have h32 : log (32 : ℝ) = 5*log 2 := by
    rw [show (32 : ℝ) = 2^5 by norm_num,Real.log_pow]
    norm_num
  rw [h32] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem height_product_ge_one (p q : ℕ) : 1 ≤ laurentHeight p*laurentHeight q := by
  calc
    (1 : ℝ) = 1*1 := by norm_num
    _ ≤ _ := mul_le_mul (height_ge_one p) (height_ge_one q) zero_le_one (height_pos p).le

/-- Small-radius exponent cap for `r = R-1 ≤ 22` and comparison prime `q ≤ 31`. -/
theorem laurent_cap_small (hL : Laurent) {p q s t : ℕ} {k M r : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hs : 0 < s) (ht : 0 < t)
    (hk : 10000 ≤ k) (hr : 0 < r) (hr22 : r ≤ 22) (hq31 : q ≤ 31)
    (hwidth : (M-k)^2 ≤ 9*r*k)
    (hps1 : k < (p : ℝ)^s) (hps2 : (p : ℝ)^s ≤ M)
    (hqt1 : k < (q : ℝ)^t) (hqt2 : (q : ℝ)^t ≤ M) : s < 25000 := by
  have hM := width_upper (C := 9*r) (by linarith : 0 < k) (by linarith) hwidth
  have hC : 0 < 9*r := by positivity
  have hlogC : log (9*r)+1 ≤ 7 := by
    have hl := Real.log_le_log hC (show 9*r ≤ 256 by linarith)
    rw [show (256 : ℝ) = 2^8 by norm_num,Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_lt_d9]
  have hLC : log (9*r)+1 ≤ 7*laurentHeight p*laurentHeight q := by
    nlinarith only [hlogC,height_product_ge_one p q]
  have hcap := laurent_local_cap hL hp hq hpq hs ht (by linarith : 1 ≤ k) hC hM
    hwidth hLC hps1 hps2 hqt1 hqt2
  have hqheight : laurentHeight q ≤ 3.435 := by
    unfold laurentHeight
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hqR : (q : ℝ) ≤ 31 := by exact_mod_cast hq31
    exact max_le (by norm_num) ((Real.log_le_log hqpos hqR).trans log_31_bound.le)
  by_contra! hbad
  have hsR : (25000 : ℝ) ≤ s := by exact_mod_cast hbad
  have hlow : (25000 : ℝ)*0.6931*laurentHeight p ≤ (s : ℝ)*log p := calc
    _ = (25000 : ℝ)*(0.6931*laurentHeight p) := by ring
    _ ≤ (25000 : ℝ)*log p := mul_le_mul_of_nonneg_left (log_height_lower hp) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hsR (log_prime_pos hp).le
  have hu : 5040*laurentHeight p*laurentHeight q ≤ 17312.4*laurentHeight p := by
    calc
      _ = (5040*laurentHeight q)*laurentHeight p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (height_pos p).le
  nlinarith only [hcap,hlogC,hlow,hu,height_ge_one p]

/-- Sharper exponent cap for the `R = 5` branch, using the comparison prime 2. -/
theorem laurent_cap_R5 (hL : Laurent) {p s t : ℕ} {k M : ℝ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hs : 0 < s) (ht : 0 < t)
    (hk : 10000 ≤ k) (hwidth : (M-k)^2 ≤ 25*k)
    (hps1 : k < (p : ℝ)^s) (hps2 : (p : ℝ)^s ≤ M)
    (hqt1 : k < (2 : ℝ)^t) (hqt2 : (2 : ℝ)^t ≤ M) : s < 5045 := by
  have hM := width_upper (C := 25) (by linarith : 0 < k) (by linarith) hwidth
  have hlogC : log (25 : ℝ)+1 < 5 := by
    rw [show (25 : ℝ) = 5^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_five_lt_d9]
  have hLC : log (25 : ℝ)+1 ≤ 7*laurentHeight p*laurentHeight 2 := by
    nlinarith only [hlogC,height_product_ge_one p 2]
  have hcap := laurent_local_cap hL hp Nat.prime_two hp2 hs ht (by linarith : 1 ≤ k)
    (by norm_num : (0 : ℝ) < 25) hM hwidth hLC hps1 hps2 hqt1 hqt2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlogp : 1 ≤ log p := by rw [← height_eq_log hp3]; exact height_ge_one _
  rw [height_eq_log hp3,height_two,mul_one] at hcap
  by_contra! hbad
  have hsR : (5045 : ℝ) ≤ s := by exact_mod_cast hbad
  have hh := mul_le_mul_of_nonneg_right hsR (log_prime_pos hp).le
  nlinarith only [hh,hcap,hlogC,hlogp]

/-- Large-radius exponent cap using a distinct comparison prime in `(R,4R/3]`. -/
theorem laurent_cap_large (hL : Laurent) {p q s t : ℕ} {k M r R : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hs : 0 < s) (ht : 0 < t)
    (hR : 24 ≤ R) (hr : 0 < r) (hrR : r ≤ R) (hk : R^4/2 < k)
    (hqR : R < (q : ℝ)) (hqR' : (q : ℝ) ≤ 4*R/3)
    (hwidth : (M-k)^2 ≤ 9*r*k)
    (hps1 : k < (p : ℝ)^s) (hps2 : (p : ℝ)^s ≤ M)
    (hqt1 : k < (q : ℝ)^t) (hqt2 : (q : ℝ)^t ≤ M) : (s : ℝ) < 9000*log R := by
  have hRpos : 0 < R := by linarith
  have hR3 : (18 : ℝ) ≤ R^3 := by
    exact (by norm_num : (18 : ℝ) ≤ 24^3).trans (pow_le_pow_left₀ (by norm_num) hR _)
  have hR4 : 18*R ≤ R^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR3) hRpos.le]
  have hk1 : 1 ≤ k := by linarith
  have hM := width_upper (C := 9*r) (by linarith : 0 < k) (by linarith) hwidth
  have hC : 0 < 9*r := by positivity
  have hlogR : 3 ≤ log R := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 24) hR
    rw [show (24 : ℝ) = 3*2^3 by norm_num,Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (by norm_num : ((2 : ℝ)^3) ≠ 0),Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]
  have hlogC : log (9*r)+1 ≤ log R+4 := by
    have hl := Real.log_le_log hC (show 9*r ≤ 9*R by linarith)
    rw [Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) hRpos.ne',show (9 : ℝ) = 3^2 by norm_num,
      Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_three_lt_d9]
  have hq3 : 3 ≤ q := by
    by_contra! hh
    have : (q : ℝ) < 3 := by exact_mod_cast hh
    linarith
  have hqheightLow : log R ≤ laurentHeight q := by
    rw [height_eq_log hq3]
    exact (Real.log_lt_log hRpos hqR).le
  have hqheightHigh : laurentHeight q ≤ log R+1/3 := by
    rw [height_eq_log hq3]
    have hl := Real.log_le_log (show (0 : ℝ) < q by exact_mod_cast hq.pos) hqR'
    rw [show 4*R/3 = (4/3)*R by ring,Real.log_mul (by norm_num : (4/3 : ℝ) ≠ 0) hRpos.ne'] at hl
    have hl4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4/3 by norm_num)
    linarith
  have hLC : log (9*r)+1 ≤ 7*laurentHeight p*laurentHeight q := by
    nlinarith only [hlogC,hlogR,hqheightLow,mul_nonneg (sub_nonneg.mpr (height_ge_one p)) (height_pos q).le]
  have hcap := laurent_local_cap hL hp hq hpq hs ht hk1 hC hM hwidth hLC hps1 hps2 hqt1 hqt2
  have hUp1 : log R+4 ≤ (log R+4)*laurentHeight p := by
    nlinarith only [mul_nonneg (show 0 ≤ log R + 4 by linarith) (sub_nonneg.mpr (height_ge_one p))]
  have hUp2 : 5040*laurentHeight p*laurentHeight q ≤ 5040*laurentHeight p*(log R+1/3) := by
    exact mul_le_mul_of_nonneg_left hqheightHigh (by linarith [height_pos p])
  have hUp : (s : ℝ)*log p < laurentHeight p*(5041*log R+1684) := by
    nlinarith only [hcap,hlogC,hUp1,hUp2]
  by_contra! hbad
  have hpLow : (2/3 : ℝ)*laurentHeight p ≤ log p := by linarith [height_le_three_halves hp]
  have hDown : 6000*log R*laurentHeight p ≤ (s : ℝ)*log p := calc
    _ = (9000*log R)*((2/3 : ℝ)*laurentHeight p) := by ring
    _ ≤ (9000*log R)*log p := mul_le_mul_of_nonneg_left hpLow (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right hbad (log_prime_pos hp).le
  have hcontra : laurentHeight p*(5041*log R+1684) ≤ 6000*log R*laurentHeight p := by
    rw [mul_comm (laurentHeight p)]
    exact mul_le_mul_of_nonneg_right (by linarith) (height_pos p).le
  linarith only [hUp,hDown,hcontra]

#print axioms laurent_local_cap
#print axioms laurent_cap_small
#print axioms laurent_cap_R5
#print axioms laurent_cap_large

end

end BalancedBeta
