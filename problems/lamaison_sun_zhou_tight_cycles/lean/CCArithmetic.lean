module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCArithmetic
@[expose] public section
namespace LSZTightCycles.ShortCycle

def ccR (k : ℕ) : ℕ := (k+59)/60
def ccH (k : ℕ) : ℕ := ccR k+2
noncomputable def ccEta (k : ℕ) : ℝ := (1/3)^ccR k
noncomputable def ccEps (k : ℕ) : ℝ := 8*(k:ℝ)*ccEta k

theorem cc_params (k : ℕ) (hk : 1321≤k) :
    23≤ccR k ∧ k≤60*ccR k ∧ 60*ccR k≤k+59 ∧
    21*k≤25*(k-2-8*ccH k) ∧ 2*ccH k≤k-3 := by
  simp only [ccR,ccH]
  omega

theorem cc_complement_aux (r : ℕ) (hr : 23≤r) :
    360*(r:ℝ)*(2/3:ℝ)^r ≤ 1 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : 360*((r:ℝ)+1)*(2/3) ≤ 360*(r:ℝ) := by
      have hh : (23:ℝ)≤r := by exact_mod_cast hr
      linarith
    calc
      _ = (360*((r:ℝ)+1)*(2/3))*(2/3:ℝ)^r := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity)).trans ih

theorem cc_complement (k : ℕ) (hk : 1321≤k) :
    (2/3:ℝ)^ccR k ≤ 1/(6*(k:ℝ)) := by
  have P := cc_params k hk
  have hc : (k:ℝ)≤60*(ccR k:ℝ) := by exact_mod_cast P.2.1
  have H := cc_complement_aux (ccR k) P.1
  apply (le_div_iff₀ (by positivity : 0<6*(k:ℝ))).2
  calc
    _ ≤ 360*(ccR k:ℝ)*(2/3:ℝ)^ccR k := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 := H

theorem cc_loss_aux (r : ℕ) (hr : 23≤r) :
    28800*(r:ℝ)^2*(1/3:ℝ)^r < 1/1000 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ (1/3:ℝ), Nat.cast_succ]
    have hh : (23:ℝ)≤r := by exact_mod_cast hr
    have H : 28800*((r:ℝ)+1)^2*(1/3) ≤ 28800*(r:ℝ)^2 := by
      nlinarith [sq_nonneg ((r:ℝ)-1)]
    calc
      _ = (28800*((r:ℝ)+1)^2*(1/3))*(1/3:ℝ)^r := by ring
      _ ≤ 28800*(r:ℝ)^2*(1/3:ℝ)^r := mul_le_mul_of_nonneg_right H (by positivity)
      _ < 1/1000 := ih

theorem cc_loss (k : ℕ) (hk : 1321≤k) :
    (k:ℝ)*ccEps k < 1/1000 := by
  have P := cc_params k hk
  have hc : (k:ℝ)≤60*(ccR k:ℝ) := by exact_mod_cast P.2.1
  have H := cc_loss_aux (ccR k) P.1
  unfold ccEps ccEta
  calc
    _ = 8*(k:ℝ)^2*(1/3:ℝ)^ccR k := by ring
    _ ≤ 28800*(ccR k:ℝ)^2*(1/3:ℝ)^ccR k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have := pow_le_pow_left₀ (Nat.cast_nonneg k) hc 2
      nlinarith
    _ < 1/1000 := H

theorem cc_core_mass (k : ℕ) (hk : 1321≤k) (p : ℝ) (hp : tcDelta k<p) :
    (1/(6*(k:ℝ)) < p/2) ∧ (73/200:ℝ)<(k:ℝ)*(p-ccEps k) := by
  have H := tc_delta_lower k (by omega)
  have E := cc_loss k hk
  have hkpos : (0:ℝ)<k := by positivity
  have HP := mul_lt_mul_of_pos_left hp hkpos
  constructor
  · apply (div_lt_iff₀ (by positivity : 0<6*(k:ℝ))).2
    nlinarith
  · nlinarith

theorem cc_t_from_q (k L : ℕ) (hL : 21*k≤25*L) (a q : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hq : (73/200:ℝ)<(k:ℝ)*q)
    (hq2 : q≤a*(1-a)^(L+1)) :
    (3/5:ℝ)<(k:ℝ)*a ∧ (k:ℝ)*a<3 := by
  have hL' : (21:ℝ)*(k:ℝ)≤25*(L:ℝ) := by exact_mod_cast hL
  have H := tc_exp_upper a ha ha1 L k hL'
  have hP : (1-a)^(L+1)≤(1-a)^L := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  apply tc_t_range
  have h1 := mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left (hP.trans H) (show (0:ℝ)≤k*a by positivity)
  rw [← mul_assoc] at h1
  linarith

theorem cc_euler_margin (k L S : ℕ) (hL : 21*k≤25*L) (hS : 25*S≤4*k) (a : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (ht : (3/5:ℝ)≤(k:ℝ)*a) :
    (1-a)^L/2 + (S:ℝ)*a*(1-a)^(L+1) < 73/200 := by
  have hL' : (21:ℝ)*(k:ℝ)≤25*(L:ℝ) := by exact_mod_cast hL
  have hS' : (25:ℝ)*(S:ℝ)≤4*(k:ℝ) := by exact_mod_cast hS
  have H := tc_exp_upper a ha ha1 L k hL'
  have hP : (1-a)^(L+1)≤(1-a)^L := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  calc
    _ ≤ (1-a)^L/2 + (S:ℝ)*a*(1-a)^L := by gcongr
    _ = (1/2 + (S:ℝ)*a)*(1-a)^L := by ring
    _ ≤ (1/2 + (4/25)*((k:ℝ)*a))*Real.exp (-(21/25)*((k:ℝ)*a)) := by
      apply mul_le_mul _ H (by positivity) (by positivity)
      nlinarith
    _ < _ := tc_euler_margin_aux _ ht

theorem cc_deficit_margin (k : ℕ) (hk : 1321≤k) (a : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hlt : (3/5:ℝ)<(k:ℝ)*a)
    (hgt : (k:ℝ)*a<3) :
    5*ccEps k < a*(1-a)^(k-2) := by
  let Q : ℕ := (k+5)/6
  have hQ : k-2≤6*Q := by dsimp [Q]; omega
  have hQ' : 6*Q≤k+5 := by dsimp [Q]; omega
  have hQreal : (6:ℝ)*(Q:ℝ)≤(k:ℝ)+5 := by exact_mod_cast hQ'
  have hkreal : (1321:ℝ)≤k := by exact_mod_cast hk
  have hkpos : (0:ℝ)<k := by positivity
  have R : (3:ℝ)*(Q:ℝ)/(k:ℝ)<51/100 := by
    apply (div_lt_iff₀ hkpos).2
    linarith
  have ha3 : a<3/(k:ℝ) := by
    apply (lt_div_iff₀ hkpos).2; linarith
  have B := one_add_mul_le_pow (show (-2:ℝ)≤ -a by linarith) Q
  have LQ : (49/100:ℝ)<(1-a)^Q := by
    have HH := mul_le_mul_of_nonneg_left ha3.le (Nat.cast_nonneg Q)
    have HH' : (Q:ℝ)*a≤3*(Q:ℝ)/(k:ℝ) := by
      convert HH using 1 ; ring
    rw [←sub_eq_add_neg] at B
    linarith [B,R,HH']
  have LP : (49/100:ℝ)^6≤(1-a)^(k-2) := by
    calc
      _ ≤ ((1-a)^Q)^6 := pow_le_pow_left₀ (by norm_num) LQ.le 6
      _ = (1-a)^(6*Q) := by rw [←pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hQ
  apply lt_of_mul_lt_mul_left (a := (k:ℝ)) _ (by positivity)
  have E := cc_loss k hk
  have HP := mul_le_mul hlt.le LP (by positivity) (by positivity : 0≤(k:ℝ)*a)
  have R0 : (5/1000:ℝ)< (3/5)*(49/100)^6 := by norm_num
  nlinarith


end LSZTightCycles.ShortCycle
