module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic
@[expose] public section
namespace LSZTightCycles.ShortCycle

def tcR (k : ℕ) : ℕ := (k+29)/30
def tcH (k : ℕ) : ℕ := tcR k+2
def tcL (k : ℕ) : ℕ := k+1-4*tcH k
def tcS (k : ℕ) : ℕ := k-2-tcL k
noncomputable def tcEta (k : ℕ) : ℝ := (1/3)^tcR k
noncomputable def tcEps (k : ℕ) : ℝ := 8*(k:ℝ)*tcEta k
noncomputable def tcDelta (k : ℕ) : ℝ := (k-1:ℝ)^(k-1)/(k:ℝ)^k

theorem tc_params (k : ℕ) (hk : 601≤k) :
    21≤tcR k ∧ k≤30*tcR k ∧ 30*tcR k≤k+29 ∧
    tcL k+4*tcH k=k+1 ∧ 21*k≤25*tcL k ∧
    tcS k+tcL k=k-2 ∧ 25*tcS k≤4*k ∧ 2*tcH k≤k-3 := by
  simp only [tcS, tcL, tcH, tcR]
  omega

theorem tc_complement_aux (r : ℕ) (hr : 21≤r) :
    180*(r:ℝ)*(2/3:ℝ)^r ≤ 1 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : 180*((r:ℝ)+1)*(2/3) ≤ 180*(r:ℝ) := by
      have hh : (21:ℝ)≤r := by exact_mod_cast hr
      linarith
    calc
      _ = (180*((r:ℝ)+1)*(2/3))*(2/3:ℝ)^r := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity)).trans ih

theorem tc_complement (k : ℕ) (hk : 601≤k) :
    (2/3:ℝ)^tcR k ≤ 1/(6*(k:ℝ)) := by
  have P := tc_params k hk
  have hc : (k:ℝ)≤30*(tcR k:ℝ) := by exact_mod_cast P.2.1
  have H := tc_complement_aux (tcR k) P.1
  apply (le_div_iff₀ (by positivity : 0<6*(k:ℝ))).2
  calc
    _ ≤ 180*(tcR k:ℝ)*(2/3:ℝ)^tcR k := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 := H

theorem tc_loss_aux (r : ℕ) (hr : 21≤r) :
    7200*(r:ℝ)^2*(1/3:ℝ)^r < 1/1000 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ (1/3:ℝ), Nat.cast_succ]
    have hh : (21:ℝ)≤r := by exact_mod_cast hr
    have H : 7200*((r:ℝ)+1)^2*(1/3) ≤ 7200*(r:ℝ)^2 := by
      nlinarith [sq_nonneg ((r:ℝ)-1)]
    calc
      _ = (7200*((r:ℝ)+1)^2*(1/3))*(1/3:ℝ)^r := by ring
      _ ≤ 7200*(r:ℝ)^2*(1/3:ℝ)^r := mul_le_mul_of_nonneg_right H (by positivity)
      _ < 1/1000 := ih

theorem tc_loss (k : ℕ) (hk : 601≤k) :
    (k:ℝ)*tcEps k < 1/1000 := by
  have P := tc_params k hk
  have hc : (k:ℝ)≤30*(tcR k:ℝ) := by exact_mod_cast P.2.1
  have H := tc_loss_aux (tcR k) P.1
  unfold tcEps tcEta
  calc
    _ = 8*(k:ℝ)^2*(1/3:ℝ)^tcR k := by ring
    _ ≤ 7200*(tcR k:ℝ)^2*(1/3:ℝ)^tcR k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have := pow_le_pow_left₀ (Nat.cast_nonneg k) hc 2
      nlinarith
    _ < 1/1000 := H

theorem tc_delta_lower (k : ℕ) (hk : 601≤k) :
    (366/1000:ℝ) < (k:ℝ)*tcDelta k := by
  have hkpos : (0:ℝ)<k := by positivity
  have hj : (0:ℝ)<(k:ℝ)-1 := by
    have hkR : (601:ℝ)≤k := by exact_mod_cast hk
    linarith
  have he : Real.exp (1/((k:ℝ)-1)) ≥ (1+1/((k:ℝ)-1)) := by
    linarith [Real.add_one_le_exp (1/((k:ℝ)-1))]
  have hh : 1/Real.exp (1/((k:ℝ)-1)) ≤ ((k:ℝ)-1)/(k:ℝ) := by
    apply (div_le_div_iff₀ (Real.exp_pos _) hkpos).2
    have H := mul_le_mul_of_nonneg_right he hj.le
    have R : (1+1/((k:ℝ)-1))*((k:ℝ)-1)=(k:ℝ) := by field_simp; ring
    rw [R] at H
    simpa [mul_comm] using H
  have hhP := pow_le_pow_left₀ (by positivity : 0≤1/Real.exp (1/((k:ℝ)-1))) hh (k-1)
  have Hn : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (show 1≤k by omega)]; norm_num
  have HH : (1/Real.exp (1/((k:ℝ)-1)))^(k-1)=Real.exp (-1) := by
    rw [div_pow, one_pow, ← Real.exp_nat_mul, Hn, show ((k:ℝ)-1)*(1/((k:ℝ)-1))=1 by field_simp, Real.exp_neg, one_div]
  rw [HH] at hhP
  have hnum : (366/1000:ℝ)<Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    apply (lt_div_iff₀ (Real.exp_pos 1)).2
    nlinarith [Real.exp_one_lt_d9]
  have hid : (k:ℝ)*tcDelta k=(((k:ℝ)-1)/(k:ℝ))^(k-1) := by
    unfold tcDelta
    have KP : (k:ℝ)^k=(k:ℝ)^(k-1)*(k:ℝ) := calc
      _ = (k:ℝ)^(k-1+1) := congrArg (fun j : ℕ => (k:ℝ)^j) (by omega)
      _ = _ := pow_succ _ _
    rw [div_pow, KP]
    field_simp
  rw [hid]
  exact hnum.trans_le hhP

theorem tc_core_mass (k : ℕ) (hk : 601≤k) (p : ℝ) (hp : tcDelta k<p) :
    (1/(6*(k:ℝ)) < p/2) ∧ (73/200:ℝ)<(k:ℝ)*(p-tcEps k) := by
  have H := tc_delta_lower k hk
  have E := tc_loss k hk
  have hkpos : (0:ℝ)<k := by positivity
  have HP := mul_lt_mul_of_pos_left hp hkpos
  constructor
  · apply (div_lt_iff₀ (by positivity : 0<6*(k:ℝ))).2
    nlinarith
  · nlinarith

theorem tc_exp_lower (x : ℝ) (hx : 0≤x) :
    (1+x/30)^30 ≤ Real.exp x := by
  have H := pow_le_pow_left₀ (by positivity : 0≤1+x/30)
    (show 1+x/30 ≤ Real.exp (x/30) by linarith [Real.add_one_le_exp (x/30)]) 30
  rw [← Real.exp_nat_mul] at H
  convert H using 1 ; norm_num ; ring

theorem tc_endpoint_small :
    (3/5:ℝ)*Real.exp (-63/125) < 73/200 := by
  rw [show (-63/125:ℝ)=-(63/125) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  have H := tc_exp_lower (63/125) (by norm_num)
  have R : (3/5:ℝ) < (73/200)*(1+(63:ℝ)/(125*30))^30 := by norm_num
  have H' : (1+(63:ℝ)/(125*30))^30 ≤ Real.exp (63/125) := by convert H using 2 ; norm_num
  linarith

theorem tc_endpoint_large :
    (3:ℝ)*Real.exp (-63/25) < 73/200 := by
  rw [show (-63/25:ℝ)=-(63/25) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  have H := tc_exp_lower (63/25) (by norm_num)
  have R : (3:ℝ) < (73/200)*(1+(63:ℝ)/(25*30))^30 := by norm_num
  have H' : (1+(63:ℝ)/(25*30))^30 ≤ Real.exp (63/25) := by convert H using 2 ; norm_num
  linarith

theorem tc_exp_upper (a : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (L k : ℕ) (hL : (21:ℝ)*(k:ℝ)≤25*(L:ℝ)) :
    (1-a)^L ≤ Real.exp (-(21/25)*((k:ℝ)*a)) := by
  have H := pow_le_pow_left₀ (by linarith : 0≤1-a)
    (show 1-a≤Real.exp (-a) by linarith [Real.add_one_le_exp (-a)]) L
  rw [← Real.exp_nat_mul] at H
  apply H.trans
  apply Real.exp_le_exp.mpr
  nlinarith

theorem tc_t_range (t : ℝ) (ht : (73/200:ℝ)<t*Real.exp (-(21/25)*t)) :
    (3/5:ℝ)<t ∧ t<3 := by
  constructor
  · by_contra! h
    let d := (3/5:ℝ)-t
    have hd : 0≤d := by dsimp [d]; linarith
    have h1 : t ≤ (3/5:ℝ)*Real.exp (-(21/25)*d) := by
      have H := Real.add_one_le_exp (-(21/25)*d)
      dsimp [d] at *
      linarith
    have H := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(21/25)*t))
    rw [mul_assoc, ← Real.exp_add, show -(21/25:ℝ)*d+(-(21/25)*t)=-63/125 by dsimp [d]; ring] at H
    exact (not_lt_of_ge (H.trans tc_endpoint_small.le)) ht
  · by_contra! h
    let d := t-(3:ℝ)
    have hd : 0≤d := by dsimp [d]; linarith
    have h1 : t ≤ (3:ℝ)*Real.exp ((21/25)*d) := by
      have H := Real.add_one_le_exp ((21/25)*d)
      dsimp [d] at *
      linarith
    have H := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(21/25)*t))
    rw [mul_assoc, ← Real.exp_add, show (21/25:ℝ)*d+(-(21/25)*t)=-63/25 by dsimp [d]; ring] at H
    exact (not_lt_of_ge (H.trans tc_endpoint_large.le)) ht

theorem tc_euler_margin_aux (t : ℝ) (ht : (3/5:ℝ)≤t) :
    (1/2+(4/25)*t)*Real.exp (-(21/25)*t) < 73/200 := by
  let d := t-(3/5:ℝ)
  have hd : 0≤d := by dsimp [d]; linarith
  have h1 : 1/2+(4/25)*t ≤ (149/250:ℝ)*Real.exp ((21/25)*d) := by
    have H := Real.add_one_le_exp ((21/25)*d)
    dsimp [d] at *
    linarith
  have H := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(21/25)*t))
  rw [mul_assoc, ← Real.exp_add, show (21/25:ℝ)*d+(-(21/25)*t)=-63/125 by dsimp [d]; ring] at H
  calc
    _ ≤ (149/250:ℝ)*Real.exp (-63/125) := H
    _ ≤ (3/5:ℝ)*Real.exp (-63/125) := mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
    _ < _ := tc_endpoint_small

theorem tc_t_from_q (k : ℕ) (hk : 601≤k) (a q : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hq : (73/200:ℝ)<(k:ℝ)*q)
    (hq2 : q≤a*(1-a)^(tcL k+1)) :
    (3/5:ℝ)<(k:ℝ)*a ∧ (k:ℝ)*a<3 := by
  have P := tc_params k hk
  have hL : (21:ℝ)*(k:ℝ)≤25*(tcL k:ℝ) := by exact_mod_cast P.2.2.2.2.1
  have H := tc_exp_upper a ha ha1 (tcL k) k hL
  have hP : (1-a)^(tcL k+1)≤(1-a)^tcL k := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  apply tc_t_range
  have h1 := mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left (hP.trans H) (show (0:ℝ)≤k*a by positivity)
  rw [← mul_assoc] at h1
  linarith

theorem tc_euler_margin (k : ℕ) (hk : 601≤k) (a : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (ht : (3/5:ℝ)≤(k:ℝ)*a) :
    (1-a)^tcL k/2 + (tcS k:ℝ)*a*(1-a)^(tcL k+1) < 73/200 := by
  have P := tc_params k hk
  have hL : (21:ℝ)*(k:ℝ)≤25*(tcL k:ℝ) := by exact_mod_cast P.2.2.2.2.1
  have hS : (25:ℝ)*(tcS k:ℝ)≤4*(k:ℝ) := by exact_mod_cast P.2.2.2.2.2.2.1
  have H := tc_exp_upper a ha ha1 (tcL k) k hL
  have hP : (1-a)^(tcL k+1)≤(1-a)^tcL k := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  calc
    _ ≤ (1-a)^tcL k/2 + (tcS k:ℝ)*a*(1-a)^tcL k := by gcongr
    _ = (1/2 + (tcS k:ℝ)*a)*(1-a)^tcL k := by ring
    _ ≤ (1/2 + (4/25)*((k:ℝ)*a))*Real.exp (-(21/25)*((k:ℝ)*a)) := by
      apply mul_le_mul _ H (by positivity) (by positivity)
      nlinarith
    _ < _ := tc_euler_margin_aux _ ht

theorem tc_deficit_margin (k : ℕ) (hk : 601≤k) (a : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hlt : (3/5:ℝ)<(k:ℝ)*a)
    (hgt : (k:ℝ)*a<3) :
    3*tcEps k < a*(1-a)^(k-2) := by
  let Q : ℕ := (k+5)/6
  have hQ : k-2≤6*Q := by dsimp [Q]; omega
  have hQ' : 6*Q≤k+5 := by dsimp [Q]; omega
  have hQreal : (6:ℝ)*(Q:ℝ)≤(k:ℝ)+5 := by exact_mod_cast hQ'
  have hkreal : (601:ℝ)≤k := by exact_mod_cast hk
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
  have E := tc_loss k hk
  have HP := mul_le_mul hlt.le LP (by positivity) (by positivity : 0≤(k:ℝ)*a)
  have R0 : (3/1000:ℝ)< (3/5)*(49/100)^6 := by norm_num
  nlinarith


theorem tc_bernoulli_max (n : ℕ) (hn : 0<n) (y : ℝ) (hy : 0≤y) :
    (((n:ℝ)+1)-(n:ℝ)*y)*y^n ≤ 1 := by
  rcases hy.eq_or_lt with h | h
  · have H : y=0 := h.symm
    rw [H, zero_pow (Nat.ne_of_gt hn), mul_zero]
    norm_num
  have H : (2:ℝ)≤y+1/y := by
    have H' : (2:ℝ)*y≤y*y+1 := by nlinarith [sq_nonneg (y-1)]
    have E : y + 1/y = (y*y+1)/y := by field_simp
    rw [E]
    exact (le_div_iff₀ h).2 (by simpa [mul_assoc] using H')
  have H2 : ((n:ℝ)+1)-(n:ℝ)*y ≤ 1+(n:ℝ)*(1/y-1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (show (0:ℝ)≤y+1/y-2 by linarith)]
  have hdiv : (0:ℝ)≤1/y := by positivity
  have H3 := one_add_mul_le_pow (show (-2:ℝ)≤1/y-1 by linarith) n
  have H4 : ((n:ℝ)+1)-(n:ℝ)*y ≤ (1/y)^n := by
    apply H2.trans
    convert H3 using 1 ; ring
  have H5 := mul_le_mul_of_nonneg_right H4 (show 0≤y^n by positivity)
  rw [div_pow, one_pow, div_mul_cancel₀ _ (pow_ne_zero _ h.ne')] at H5
  exact H5

theorem tc_max_prod_succ (n : ℕ) (hn : 0<n) (a : ℝ) (_ha : 0≤a) (ha1 : a≤1) :
    a*(1-a)^n ≤ (1/((n:ℝ)+1))*((n:ℝ)/((n:ℝ)+1))^n := by
  let c : ℝ := (n:ℝ)/((n:ℝ)+1)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hc : 0<c := by dsimp [c]; positivity
  let y := (1-a)/c
  have hy : 0≤y := by dsimp [y]; positivity
  have H := tc_bernoulli_max n hn y hy
  have H' := mul_le_mul_of_nonneg_right H (show 0≤c^n/((n:ℝ)+1) by positivity)
  have Hleft : ((((n:ℝ)+1)-(n:ℝ)*y)*y^n)*(c^n/((n:ℝ)+1))=a*(1-a)^n := by
    have hyc : y*c=1-a := by dsimp [y]; field_simp
    have hcoef : (((n:ℝ)+1)-(n:ℝ)*y)/((n:ℝ)+1)=a := by
      have hh : (n:ℝ)=c*((n:ℝ)+1) := by dsimp [c]; field_simp
      apply (div_eq_iff (by positivity : (n:ℝ)+1≠0)).2
      linear_combination -y*hh - ((n:ℝ)+1)*hyc
    calc
      _ = ((((n:ℝ)+1)-(n:ℝ)*y)/((n:ℝ)+1))*(y*c)^n := by rw [mul_pow]; ring
      _ = _ := by rw [hcoef,hyc]
  rw [Hleft, one_mul] at H'
  dsimp [c] at H'
  simpa [div_eq_mul_inv, mul_comm] using H'

theorem tc_delta_upper (k : ℕ) (hk : 2≤k) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    a*(1-a)^(k-1) ≤ tcDelta k := by
  have H := tc_max_prod_succ (k-1) (by omega) a ha ha1
  have hcast : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (show 1≤k by omega)]; norm_num
  rw [hcast, sub_add_cancel] at H
  have hid : (1/(k:ℝ))*(((k:ℝ)-1)/(k:ℝ))^(k-1)=tcDelta k := by
    unfold tcDelta
    have KP : (k:ℝ)^k=(k:ℝ)^(k-1)*(k:ℝ) := calc
      _ = (k:ℝ)^(k-1+1) := congrArg (fun j : ℕ => (k:ℝ)^j) (by omega)
      _ = _ := pow_succ _ _
    rw [div_pow, KP]
    ring
  rwa [hid] at H

theorem tc_one_over (n : ℕ) (hn : 1<n) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    a*(1-a)^(n-1) ≤ 1/(n:ℝ) := by
  have H := tc_max_prod_succ (n-1) (by omega) a ha ha1
  have hcast : ((n-1:ℕ):ℝ)+1=(n:ℝ) := by exact_mod_cast Nat.sub_add_cancel (show 1≤n by omega)
  rw [hcast] at H
  apply H.trans
  calc
    _ ≤ (1/(n:ℝ))*1 := mul_le_mul_of_nonneg_left (by
      apply pow_le_one₀ (by positivity)
      apply (div_le_one (by positivity : (0:ℝ)<n)).2
      linarith) (by positivity)
    _ = _ := mul_one _
  /-
  apply pow_le_one₀ (by positivity)
  apply (div_le_one (by positivity : (0:ℝ)<n)).2
  linarith -/

theorem tc_one_special (L : ℕ) (hL : 1≤L) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    a*(1-a)^(L-1)≤1/(L:ℝ) := by
  by_cases H : L=1
  · subst L; simpa using ha1
  exact tc_one_over L (by omega) a ha ha1

theorem tc_fourL_contra (k L : ℕ) (hk : 0<k) (hL : 21*k≤25*L) :
    (1/4:ℝ)*(1/(L:ℝ)) < (73/200:ℝ)/(k:ℝ) := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hLR : (21:ℝ)*(k:ℝ)≤25*(L:ℝ) := by exact_mod_cast hL
  have hLpos : (0:ℝ)<L := by linarith
  rw [show (1/4:ℝ)*(1/(L:ℝ))=(1/4:ℝ)/(L:ℝ) by ring]
  apply (div_lt_div_iff₀ hLpos hkR).2
  linarith

end LSZTightCycles.ShortCycle
