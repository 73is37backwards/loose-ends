module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeData
public import problems.lamaison_sun_zhou_tight_cycles.lean.ECArithmetic
@[expose] public section
namespace LSZTightCycles.GeneralCycle
set_option maxRecDepth 8192
open LSZTightCycles.ShortCycle

noncomputable def fsEta (b : ℕ) : ℝ := (1/3)^fsR b
noncomputable def fsEps (b k : ℕ) : ℝ := (2:ℝ)^15*(k:ℝ)^12*fsEta b
noncomputable def fsRho (b : ℕ) : ℝ := 1/(2:ℝ)^(10*b)

theorem fs_big_exponent (b : ℕ) (hb : 512≤b) :
    2000*(b+1)+100≤2^(2*b) := by
  induction b, hb using Nat.le_induction with
  | base =>
    calc
      _ ≤ (2:ℕ)^21 := by norm_num
      _ ≤ _ := pow_le_pow_right' (by norm_num) (by omega)
  | succ b hb ih =>
    rw [show 2*(b+1)=2*b+2 by omega, pow_add]
    norm_num
    omega

theorem fs_small_exponent (b : ℕ) (hb : 512≤b) :
    120*(b+1)+2≤2^(b-5) := by
  induction b, hb using Nat.le_induction with
  | base =>
    calc
      _ ≤ (2:ℕ)^16 := by norm_num
      _ ≤ _ := pow_le_pow_right' (by norm_num) (by omega)
  | succ b hb ih =>
    rw [show b+1-5=b-5+1 by omega, pow_succ]
    omega

theorem fs_k_large {b k : ℕ} (hs : fsSlab b k) : 10000000000≤k := by
  have H : (2:ℕ)^34≤2^(120*b) := pow_le_pow_right' (by norm_num) (by have hb := hs.1; omega)
  exact (by norm_num : 10000000000≤(2:ℕ)^34).trans (H.trans hs.2.1)

theorem fs_complement {b k : ℕ} (hs : fsSlab b k) :
    (2/3:ℝ)^fsR b < 1/(6*(k:ℝ)) := by
  have hR : 2*(120*(b+1)+3)≤fsR b := by
    unfold fsR
    have H := fs_big_exponent b hs.1
    omega
  have H := pow_le_pow_of_le_one (by norm_num : 0≤(2/3:ℝ)) (by norm_num) hR
  rw [pow_mul] at H
  have H' : ((2/3:ℝ)^2)^(120*(b+1)+3)≤(1/2:ℝ)^(120*(b+1)+3) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hk : (k:ℝ)<(2:ℝ)^(120*(b+1)) := by exact_mod_cast hs.2.2
  have hkpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by have H := fs_k_large hs; omega)
  apply (lt_div_iff₀ (by positivity)).2
  calc
    _ ≤ (1/2:ℝ)^(120*(b+1)+3)*(6*(k:ℝ)) :=
      mul_le_mul_of_nonneg_right (H.trans H') (by positivity)
    _ < (1/2:ℝ)^(120*(b+1)+3)*(6*(2:ℝ)^(120*(b+1))) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ < 1 := by rw [pow_add, div_pow, one_pow]; norm_num; field_simp; norm_num

theorem fs_loss {b k : ℕ} (hs : fsSlab b k) :
    (k:ℝ)*fsEps b k < 1/1000000000000 := by
  have hk : (k:ℝ)≤(2:ℝ)^(120*(b+1)) := by exact_mod_cast hs.2.2.le
  have hR : 15+1560*(b+1)+41≤fsR b := by
    unfold fsR
    have H := fs_big_exponent b hs.1
    omega
  have HP : (k:ℝ)^13≤(2:ℝ)^(1560*(b+1)) := by
    have H := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 13
    rw [←pow_mul] at H
    rw [show 120*(b+1)*13=1560*(b+1) by omega] at H
    exact H
  have HE : (1/3:ℝ)^fsR b≤(1/2:ℝ)^(15+1560*(b+1)+41) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/3:ℝ)≤1/2) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hR)
  unfold fsEps fsEta
  calc
    _ = (2:ℝ)^15*(k:ℝ)^13*(1/3:ℝ)^fsR b := by ring
    _ ≤ (2:ℝ)^15*(2:ℝ)^(1560*(b+1))*(1/2:ℝ)^(15+1560*(b+1)+41) := by
      gcongr
    _ < _ := by
      rw [←pow_add, pow_add (1/2:ℝ), div_pow, one_pow]
      field_simp
      norm_num

theorem fs_small_pow {b k : ℕ} (hs : fsSlab b k) :
    (9/10:ℝ)^(2^(b-2)) < 1/(3*(k:ℝ)) := by
  have hn : 2^(b-2)=8*2^(b-5) := by
    rw [show b-2=3+(b-5) by have hb := hs.1; omega, pow_add]; norm_num
  rw [hn,pow_mul]
  have H := pow_le_pow_left₀ (by norm_num : 0≤(9/10:ℝ)^8)
    (by norm_num : (9/10:ℝ)^8≤1/2) (2^(b-5))
  have H' := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
    (fs_small_exponent b hs.1)
  have hk : (k:ℝ)<(2:ℝ)^(120*(b+1)) := by exact_mod_cast hs.2.2
  have hkpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by have H := fs_k_large hs; omega)
  apply (lt_div_iff₀ (by positivity)).2
  calc
    _ ≤ (1/2:ℝ)^(120*(b+1)+2)*(3*(k:ℝ)) :=
      mul_le_mul_of_nonneg_right (H.trans H') (by positivity)
    _ < (1/2:ℝ)^(120*(b+1)+2)*(3*(2:ℝ)^(120*(b+1))) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ < 1 := by rw [pow_add, div_pow, one_pow]; norm_num; field_simp; norm_num

theorem fs_rho_pos (b : ℕ) : 0<fsRho b := by unfold fsRho; positivity

theorem fs_rho_le_one (b : ℕ) : fsRho b≤1 := by
  unfold fsRho
  apply div_le_one_of_le₀ _ (by positivity)
  exact one_le_pow₀ (by norm_num)

theorem fs_tiny_pow {b k : ℕ} (hs : fsSlab b k) :
    fsRho b^13 < 1/(3*(k:ℝ)) := by
  have hE : 120*(b+1)+2≤130*b := by have hb := hs.1; omega
  have hk : (k:ℝ)<(2:ℝ)^(120*(b+1)) := by exact_mod_cast hs.2.2
  unfold fsRho
  rw [div_pow,one_pow,←pow_mul,show 10*b*13=130*b by omega]
  have hkpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by have H := fs_k_large hs; omega)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have H : (2:ℝ)^(120*(b+1)+2)≤(2:ℝ)^(130*b) :=
    pow_le_pow_right₀ (by norm_num) hE
  rw [pow_add] at H
  norm_num at H ⊢
  linarith

theorem fs_gbad_pow {b k : ℕ} (hs : fsSlab b k) :
    (1-fsRho b/2)^(2*2^(10*b)*(120*(b+1)+2)) < 1/(3*(k:ℝ)) := by
  have h1 := fs_rho_le_one b
  have H := pow_le_pow_left₀ (show 0≤1-fsRho b/2 by linarith)
    (show 1-fsRho b/2≤Real.exp (-(fsRho b/2)) by linarith [Real.add_one_le_exp (-(fsRho b/2))])
    (2*2^(10*b))
  rw [←Real.exp_nat_mul] at H
  have he : ((2*2^(10*b):ℕ):ℝ)*(-(fsRho b/2)) = -1 := by
    push_cast
    unfold fsRho
    field_simp
  rw [he] at H
  have Hexp : Real.exp (-1)≤1/2 := by
    rw [Real.exp_neg,←one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).2
    norm_num
    linarith [Real.add_one_le_exp 1]
  rw [pow_mul]
  have HH := pow_le_pow_left₀ (pow_nonneg (show 0≤1-fsRho b/2 by linarith) _)
    (H.trans Hexp) (120*(b+1)+2)
  have hk : (k:ℝ)<(2:ℝ)^(120*(b+1)) := by exact_mod_cast hs.2.2
  have hkpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by have H := fs_k_large hs; omega)
  apply (lt_div_iff₀ (by positivity)).2
  calc
    _ ≤ (1/2:ℝ)^(120*(b+1)+2)*(3*(k:ℝ)) :=
      mul_le_mul_of_nonneg_right HH (by positivity)
    _ < (1/2:ℝ)^(120*(b+1)+2)*(3*(2:ℝ)^(120*(b+1))) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ < 1 := by rw [pow_add,div_pow,one_pow]; norm_num; field_simp; norm_num

theorem fs_gbad_card_bound {b : ℕ} (hb : 512≤b) :
    2^b+2*2^(10*b)*(120*(b+1)+2)≤2^(12*b) := by
  have H := fs_small_exponent b hb
  have H' : 120*(b+1)+2≤2^b := H.trans
    (pow_le_pow_right' (by norm_num) (by omega))
  have hp : (2:ℕ)^b≤2^(10*b) := pow_le_pow_right' (by norm_num) (by omega)
  have hp3 : 3≤(2:ℕ)^b := (by norm_num : 3≤2^2).trans
    (pow_le_pow_right' (by norm_num) (by omega))
  calc
    _ ≤ 3*2^(10*b)*2^b := by nlinarith
    _ ≤ 2^b*2^(10*b)*2^b := by gcongr
    _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega

theorem fs_delta_lower (k : ℕ) (hk : 601≤k) :
    Real.exp (-1) ≤ (k:ℝ)*tcDelta k := by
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
  have hid : (k:ℝ)*tcDelta k=(((k:ℝ)-1)/(k:ℝ))^(k-1) := by
    unfold tcDelta
    have KP : (k:ℝ)^k=(k:ℝ)^(k-1)*(k:ℝ) := calc
      _ = (k:ℝ)^(k-1+1) := congrArg (fun j : ℕ => (k:ℝ)^j) (by omega)
      _ = _ := pow_succ _ _
    rw [div_pow, KP]
    field_simp
  rw [hid]
  exact hhP


theorem fs_core_mass {b k : ℕ} (hs : fsSlab b k) (p : ℝ) (hp : tcDelta k<p) :
    1/(6*(k:ℝ))<p/2 ∧
      Real.exp (-1)-1/1000000000000 < (k:ℝ)*(p-fsEps b k) ∧
      (73/200:ℝ)<(k:ℝ)*(p-fsEps b k) := by
  have hk := fs_k_large hs
  have hkp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have he := fs_delta_lower k (by omega)
  have hnum := tc_delta_lower k (by omega)
  have hE := fs_loss hs
  have H := mul_lt_mul_of_pos_left hp hkp
  constructor
  · apply (div_lt_iff₀ (by positivity : 0<6*(k:ℝ))).2
    nlinarith
  · constructor <;> nlinarith

end LSZTightCycles.GeneralCycle
