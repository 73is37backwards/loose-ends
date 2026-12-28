module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCArithmetic
@[expose] public section
namespace LSZTightCycles.ShortCycle

def ecR (k : ℕ) : ℕ := (k+9999)/10000
def ecH (k : ℕ) : ℕ := ecR k+2
def ecM (k : ℕ) : ℕ := 8*ecR k+14
def ecL (k : ℕ) : ℕ := k+3-2*ecM k
noncomputable def ecEta (k : ℕ) : ℝ := (1/3)^ecR k
noncomputable def ecEps (k : ℕ) : ℝ := 24*(k:ℝ)^2*ecEta k

theorem ec_params (k : ℕ) (hk : 1000000≤k) :
    100≤ecR k ∧ k≤10000*ecR k ∧ 10000*ecR k≤k+9999 ∧
    99*k≤100*ecL k ∧ ecL k≤k-2 := by
  simp only [ecL,ecM,ecR]
  omega

theorem ec_complement_aux (r : ℕ) (hr : 100≤r) :
    60000*(r:ℝ)*(2/3:ℝ)^r ≤ 1 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : 60000*((r:ℝ)+1)*(2/3) ≤ 60000*(r:ℝ) := by
      have hh : (100:ℝ)≤r := by exact_mod_cast hr
      linarith
    calc
      _ = (60000*((r:ℝ)+1)*(2/3))*(2/3:ℝ)^r := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity)).trans ih

theorem ec_complement (k : ℕ) (hk : 1000000≤k) :
    (2/3:ℝ)^ecR k ≤ 1/(6*(k:ℝ)) := by
  have P := ec_params k hk
  have hc : (k:ℝ)≤10000*(ecR k:ℝ) := by exact_mod_cast P.2.1
  have H := ec_complement_aux (ecR k) P.1
  apply (le_div_iff₀ (by positivity : 0<6*(k:ℝ))).2
  calc
    _ ≤ 60000*(ecR k:ℝ)*(2/3:ℝ)^ecR k := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 := H

theorem ec_loss_aux (r : ℕ) (hr : 100≤r) :
    24000000000000*(r:ℝ)^3*(1/3:ℝ)^r < 1/1000 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ (1/3:ℝ), Nat.cast_succ]
    have hh : (100:ℝ)≤r := by exact_mod_cast hr
    have H0 : (r:ℝ)+1≤(101/100)*(r:ℝ) := by linarith
    have H1 := pow_le_pow_left₀ (show 0≤(r:ℝ)+1 by positivity) H0 3
    rw [mul_pow] at H1
    have H : 24000000000000*((r:ℝ)+1)^3*(1/3) ≤
        24000000000000*(r:ℝ)^3 := by
      have hR : 0≤(r:ℝ)^3 := by positivity
      linarith
    calc
      _ = (24000000000000*((r:ℝ)+1)^3*(1/3))*(1/3:ℝ)^r := by ring
      _ ≤ 24000000000000*(r:ℝ)^3*(1/3:ℝ)^r :=
        mul_le_mul_of_nonneg_right H (by positivity)
      _ < 1/1000 := ih

theorem ec_loss (k : ℕ) (hk : 1000000≤k) :
    (k:ℝ)*ecEps k < 1/1000 := by
  have P := ec_params k hk
  have hc : (k:ℝ)≤10000*(ecR k:ℝ) := by exact_mod_cast P.2.1
  have H := ec_loss_aux (ecR k) P.1
  unfold ecEps ecEta
  calc
    _ = 24*(k:ℝ)^3*(1/3:ℝ)^ecR k := by ring
    _ ≤ 24000000000000*(ecR k:ℝ)^3*(1/3:ℝ)^ecR k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have H' := pow_le_pow_left₀ (Nat.cast_nonneg k) hc 3
      rw [mul_pow] at H'
      linarith
    _ < 1/1000 := H

theorem ec_bad_pow_aux (r : ℕ) (hr : 100≤r) :
    30000*(r:ℝ)<(2:ℝ)^r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ, Nat.cast_succ]
    have hR : (100:ℝ)≤r := by exact_mod_cast hr
    linarith

theorem ec_bad_pow (k : ℕ) (hk : 1000000≤k) :
    (1/2:ℝ)^ecR k < 1/(3*(k:ℝ)) := by
  have P := ec_params k hk
  have hc : (k:ℝ)≤10000*(ecR k:ℝ) := by exact_mod_cast P.2.1
  have H := ec_bad_pow_aux (ecR k) P.1
  rw [div_pow, one_pow]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith

theorem ec_core_mass (k : ℕ) (hk : 1000000≤k) (p : ℝ) (hp : tcDelta k<p) :
    (1/(6*(k:ℝ)) < p/2) ∧ (73/200:ℝ)<(k:ℝ)*(p-ecEps k) := by
  have H := tc_delta_lower k (by omega)
  have E := ec_loss k hk
  have hkpos : (0:ℝ)<k := by positivity
  have HP := mul_lt_mul_of_pos_left hp hkpos
  constructor
  · apply (div_lt_iff₀ (by positivity : 0<6*(k:ℝ))).2
    nlinarith
  · nlinarith

theorem ec_endpoint_small :
    (41/50:ℝ)*Real.exp (-4059/5000) < 73/200 := by
  rw [show (-4059/5000:ℝ)=-(4059/5000) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  have H := Real.sum_le_exp_of_nonneg (x := (4059/5000:ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  linarith

theorem ec_endpoint_large :
    (13/10:ℝ)*Real.exp (-1287/1000) < 73/200 := by
  rw [show (-1287/1000:ℝ)=-(1287/1000) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  have H := Real.sum_le_exp_of_nonneg (x := (1287/1000:ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  linarith

theorem ec_exp_upper (a : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (L k : ℕ) (hL : (99:ℝ)*(k:ℝ)≤100*(L:ℝ)) :
    (1-a)^L ≤ Real.exp (-(99/100)*((k:ℝ)*a)) := by
  have H := pow_le_pow_left₀ (by linarith : 0≤1-a)
    (show 1-a≤Real.exp (-a) by linarith [Real.add_one_le_exp (-a)]) L
  rw [← Real.exp_nat_mul] at H
  apply H.trans
  apply Real.exp_le_exp.mpr
  nlinarith

theorem ec_t_range (t : ℝ) (ht : (73/200:ℝ)<t*Real.exp (-(99/100)*t)) :
    (41/50:ℝ)<t ∧ t<13/10 := by
  constructor
  · by_contra! h
    let d := (41/50:ℝ)-t
    have hd : 0≤d := by dsimp [d]; linarith
    have h1 : t ≤ (41/50:ℝ)*Real.exp (-(99/100)*d) := by
      have H := Real.add_one_le_exp (-(99/100)*d)
      dsimp [d] at *
      linarith
    have H := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(99/100)*t))
    rw [mul_assoc, ← Real.exp_add, show -(99/100:ℝ)*d+(-(99/100)*t)=-4059/5000 by dsimp [d]; ring] at H
    exact (not_lt_of_ge (H.trans ec_endpoint_small.le)) ht
  · by_contra! h
    let d := t-(13/10:ℝ)
    have hd : 0≤d := by dsimp [d]; linarith
    have h1 : t ≤ (13/10:ℝ)*Real.exp ((99/100)*d) := by
      have H := Real.add_one_le_exp ((99/100)*d)
      dsimp [d] at *
      linarith
    have H := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(99/100)*t))
    rw [mul_assoc, ← Real.exp_add, show (99/100:ℝ)*d+(-(99/100)*t)=-1287/1000 by dsimp [d]; ring] at H
    exact (not_lt_of_ge (H.trans ec_endpoint_large.le)) ht

theorem ec_t_from_q (k L : ℕ) (_hk : 1000000≤k) (hL : 99*k≤100*L) (a q : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hq : (73/200:ℝ)<(k:ℝ)*q)
    (hq2 : q≤a*(1-a)^(L+1)) :
    (41/50:ℝ)<(k:ℝ)*a ∧ (k:ℝ)*a<13/10 := by
  have hLR : (99:ℝ)*(k:ℝ)≤100*(L:ℝ) := by exact_mod_cast hL
  have H := ec_exp_upper a ha ha1 L k hLR
  have hP : (1-a)^(L+1)≤(1-a)^L := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  apply ec_t_range
  have h1 := mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left (hP.trans H) (show (0:ℝ)≤k*a by positivity)
  rw [← mul_assoc] at h1
  linarith

theorem ec_pair_exp : Real.exp (-81/100) < 45/100 := by
  rw [show (-81/100:ℝ)=-(81/100) by ring, Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  have H := Real.sum_le_exp_of_nonneg (x := (81/100:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  linarith

theorem ec_pair_power (k L : ℕ) (hk : 1000000≤k) (hL : 99*k≤100*L)
    (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (ht : (41/50:ℝ)<(k:ℝ)*a) :
    (1-a)^(L-1) < 45/100 := by
  have hLR : (99:ℝ)*(k:ℝ)≤100*(L:ℝ) := by exact_mod_cast hL
  have hkR : (1000000:ℝ)≤k := by exact_mod_cast hk
  have hLpos : 1≤L := by omega
  have hcast : ((L-1:ℕ):ℝ)=(L:ℝ)-1 := by rw [Nat.cast_sub hLpos]; norm_num
  have h2 : (98/100:ℝ)*(k:ℝ)≤(L:ℝ)-1 := by linarith
  have h3 : (989/1000:ℝ)*(k:ℝ)≤(L:ℝ)-1 := by linarith
  have h4 : (81/100:ℝ)≤((L:ℝ)-1)*a := by
    have H := mul_le_mul_of_nonneg_right h3 ha
    nlinarith
  have HP := pow_le_pow_left₀ (show 0≤1-a by linarith)
    (show 1-a≤Real.exp (-a) by linarith [Real.add_one_le_exp (-a)]) (L-1)
  rw [← Real.exp_nat_mul, hcast] at HP
  have HH : Real.exp (((L:ℝ)-1)*(-a))≤Real.exp (-81/100) := Real.exp_le_exp.mpr (by nlinarith)
  exact (HP.trans HH).trans_lt ec_pair_exp

theorem ec_deficit_margin (k : ℕ) (hk : 1000000≤k) (a : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hlt : (3/5:ℝ)<(k:ℝ)*a)
    (hgt : (k:ℝ)*a<3) :
    3*ecEps k < a*(1-a)^(k-2) := by
  let Q : ℕ := (k+5)/6
  have hQ : k-2≤6*Q := by dsimp [Q]; omega
  have hQ' : 6*Q≤k+5 := by dsimp [Q]; omega
  have hQreal : (6:ℝ)*(Q:ℝ)≤(k:ℝ)+5 := by exact_mod_cast hQ'
  have hkreal : (1000000:ℝ)≤k := by exact_mod_cast hk
  have hkpos : (0:ℝ)<k := by positivity
  have R : (3:ℝ)*(Q:ℝ)/(k:ℝ)<51/100 := by
    apply (div_lt_iff₀ hkpos).2; linarith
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
  have E := ec_loss k hk
  have HP := mul_le_mul hlt.le LP (by positivity) (by positivity : 0≤(k:ℝ)*a)
  have R0 : (3/1000:ℝ)< (3/5)*(49/100)^6 := by norm_num
  nlinarith

end LSZTightCycles.ShortCycle
