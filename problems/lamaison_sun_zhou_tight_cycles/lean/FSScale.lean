module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSArithmetic
@[expose] public section
namespace LSZTightCycles.GeneralCycle
set_option maxRecDepth 8192

def fsScale (b i : ℕ) := 4^i*fsR b
def fsAux (b t : ℕ) := 2*fsL b*(2*t+2)

theorem fs_nat_pow_le (x y : ℕ) (h : x≤y) : (2:ℕ)^x≤2^y :=
  pow_le_pow_right' (by norm_num) h

theorem fs_R_large (b : ℕ) (hb : 512≤b) : 1000*2^b≤fsR b := by
  unfold fsR
  calc
    _ ≤ 2^10*2^b := by gcongr; norm_num
    _ = 2^(10+b) := by rw [pow_add]
    _ ≤ _ := fs_nat_pow_le _ _ (by omega)

theorem fs_L_upper (b : ℕ) (hb : 512≤b) : fsL b≤2^(2*b+2) := by
  have H : 2≤(2:ℕ)^(2*b) := (by norm_num : 2≤2^1).trans (fs_nat_pow_le _ _ (by omega))
  unfold fsL fsH fsR
  rw [pow_add]
  norm_num
  omega

theorem fs_scale_upper (b i t : ℕ) (hi : i≤12) (ht : 10*t≤11*fsScale b i) :
    t≤2^(2*b+25) := by
  have H : (4:ℕ)^i≤4^12 := pow_le_pow_right' (by norm_num) hi
  have HP : fsScale b i≤2^(2*b+24) := by
    unfold fsScale fsR
    rw [pow_add]
    norm_num at H ⊢
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2^(2*b)) H
  have HX : (2:ℕ)^(2*b+25)=2*2^(2*b+24) := by
    rw [show 2*b+25=2*b+24+1 by omega,pow_succ]
    omega
  rw [HX]
  omega

theorem fs_aux_upper (b t : ℕ) (hb : 512≤b) (ht : t≤2^(2*b+25)) :
    fsAux b t≤2^(4*b+32) := by
  have H := fs_L_upper b hb
  have Ht : 0<(2:ℕ)^(2*b+25) := by positivity
  have HS : 2*t+2≤4*2^(2*b+25) := by omega
  unfold fsAux
  calc
    _ ≤ 2*2^(2*b+2)*(4*2^(2*b+25)) := by gcongr
    _ = 2^(4*b+30) := by
      have HE : 4*b+30=(1+(2*b+2))+(2+(2*b+25)) := by omega
      rw [HE]
      simp only [pow_add]
      norm_num
    _ ≤ 2^(4*b+32) := fs_nat_pow_le _ _ (by omega)

theorem fs_large_K_upper {b k d K : ℕ} (hs : fsSlab b k) (hd : fsM b≤d)
    (hK : d*K=k) : K≤2^(80*b+120) := by
  have H : fsM b*K≤k := by rw [←hK]; gcongr
  have HE : fsM b*2^(80*b+120)=2^(120*(b+1)) := by
    unfold fsM
    rw [←pow_add]
    congr 1
    omega
  have HP : fsM b*K<fsM b*2^(80*b+120) := by
    rw [HE]
    exact H.trans_lt hs.2.2
  exact (Nat.lt_of_mul_lt_mul_left HP).le

theorem fs_large_sum_bound (b t : ℕ) (hb : 512≤b) (ht : t≤2^(2*b+25)) :
    t+fsAux b t+1≤2^(4*b+34) := by
  have H := fs_aux_upper b t hb ht
  have Ht : (2:ℕ)^(2*b+25)≤2^(4*b+32) := fs_nat_pow_le _ _ (by omega)
  have Hpos : 0<(2:ℕ)^(4*b+32) := by positivity
  have HE : (2:ℕ)^(4*b+34)=4*2^(4*b+32) := by
    rw [show 4*b+34=4*b+32+2 by omega,pow_add]
    norm_num
    omega
  rw [HE]
  omega

theorem fs_large_gap {b k d K t : ℕ} (hs : fsSlab b k) (hd : fsM b≤d)
    (hK : d*K=k) (ht : t≤2^(2*b+25)) :
    1000000*K*(t+fsAux b t+1)<fsW b := by
  have H := fs_large_K_upper hs hd hK
  have HS := fs_large_sum_bound b t hs.1 ht
  calc
    _ ≤ 2^20*2^(80*b+120)*2^(4*b+34) := by gcongr; norm_num
    _ = 2^(84*b+174) := by rw [←pow_add,←pow_add]; congr 1; omega
    _ < _ := by
      unfold fsW
      exact Nat.pow_lt_pow_right (by norm_num) (by have hb := hs.1; omega)

theorem fs_large_capacity {b d t : ℕ} (hb : 512≤b) (hd : fsM b≤d)
    (ht : t≤2^(2*b+25)) : 1000000*(t+fsAux b t+1)<d := by
  have HS := fs_large_sum_bound b t hb ht
  calc
    _ ≤ 2^20*2^(4*b+34) := by gcongr; norm_num
    _ = 2^(4*b+54) := by rw [←pow_add]; congr 1; omega
    _ < fsM b := by unfold fsM; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    _ ≤ _ := hd

theorem fs_large_exception_bound {b k B : ℕ} (hs : fsSlab b k)
    (hB : B≤100*k*(fsW b+1)*(2^(12*b)+1)) : 10^26*B≤k*k := by
  have hW : fsW b+1≤2^(90*b+1) := by
    unfold fsW
    rw [pow_succ]
    have H : 0<(2:ℕ)^(90*b) := by positivity
    omega
  have hG : (2:ℕ)^(12*b)+1≤2^(12*b+1) := by
    rw [pow_succ]
    have H : 0<(2:ℕ)^(12*b) := by positivity
    omega
  have Hmul : 10^26*100*(fsW b+1)*(2^(12*b)+1)≤k := by
    calc
      _ ≤ 2^94*2^(90*b+1)*2^(12*b+1) := by gcongr; norm_num
      _ = 2^(102*b+96) := by rw [←pow_add,←pow_add]; congr 1; omega
      _ ≤ 2^(120*b) := fs_nat_pow_le _ _ (by have hb := hs.1; omega)
      _ ≤ _ := hs.2.1
  calc
    _ ≤ 10^26*(100*k*(fsW b+1)*(2^(12*b)+1)) := by gcongr
    _ = (10^26*100*(fsW b+1)*(2^(12*b)+1))*k := by ring
    _ ≤ _ := by gcongr


theorem fs_scale_width (b i : ℕ) (hb : 512≤b) :
    2^(b+3)≤fsScale b i := by
  have H : (2:ℕ)^(b+3)≤fsR b := by unfold fsR; exact fs_nat_pow_le _ _ (by omega)
  have HI : 1≤(4:ℕ)^i := by exact Nat.one_le_pow _ _ (by norm_num)
  unfold fsScale
  exact H.trans (by nlinarith)

theorem fs_scale_interval_upper (b i t : ℕ) (hb : 512≤b) (hi : i≤12)
    (ht : t≤fsScale b i+2^(b+3)) : t≤2^(2*b+25) := by
  have H := fs_scale_width b i hb
  have HI : (4:ℕ)^i≤4^12 := Nat.pow_le_pow_right (by norm_num) hi
  have HP : fsScale b i≤2^(2*b+24) := by
    unfold fsScale fsR
    rw [pow_add]
    norm_num at HI ⊢
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2^(2*b)) HI
  rw [show 2*b+25=2*b+24+1 by omega,pow_succ]
  omega

theorem fs_large_gap_exact {b k d K t : ℕ} (hs : fsSlab b k) (hd : fsM b≤d)
    (hK : d*K=k) (hK2 : 2≤K) (ht : t≤2^(2*b+25)) :
    K*((2*t+2)*(2*fsL b+1)+4*t+10) < fsW b/10 := by
  have H := fs_large_gap hs hd hK ht
  have HE : (2*t+2)*(2*fsL b+1)+4*t+10≤12*(t+fsAux b t+1) := by
    unfold fsAux
    nlinarith
  have HP := Nat.mul_le_mul_left K HE
  have HK : 2≤K*(t+fsAux b t+1) := by nlinarith
  have H' : 10*(K*((2*t+2)*(2*fsL b+1)+4*t+10))+10≤1000000*K*(t+fsAux b t+1) := by
    nlinarith
  omega

theorem fs_large_capacity_exact {b d t : ℕ} (hb : 512≤b) (hd : fsM b≤d)
    (ht : t≤2^(2*b+25)) : (2*t+2)*(2*fsL b+1)<d := by
  have H := fs_large_capacity hb hd ht
  have HE : (2*t+2)*(2*fsL b+1)≤2*(t+fsAux b t+1) := by
    unfold fsAux
    nlinarith
  omega

theorem fs_large_t_small {b k t : ℕ} (hs : fsSlab b k) (ht : t≤2^(2*b+25)) :
    6*t<k := by
  calc
    _ ≤ 2^3*2^(2*b+25) := by gcongr; norm_num
    _ = 2^(2*b+28) := by rw [←pow_add]; congr 1; omega
    _ < 2^(120*b) := Nat.pow_lt_pow_right (by norm_num) (by have hb := hs.1; omega)
    _ ≤ _ := hs.2.1

theorem fs_L_small {b k : ℕ} (hs : fsSlab b k) : fsL b<k := by
  calc
    _ ≤ 2^(2*b+2) := fs_L_upper b hs.1
    _ < 2^(120*b) := Nat.pow_lt_pow_right (by norm_num) (by have hb := hs.1; omega)
    _ ≤ _ := hs.2.1

theorem fs_large_exception_exact {b k : ℕ} (hs : fsSlab b k) :
    10^26*(2*k*(4*fsW b+2+(2*fsW b+1)*2^(12*b))+k*(8*fsW b+1))≤k*k := by
  apply fs_large_exception_bound hs
  have HW : 0<fsW b := by unfold fsW; positivity
  nlinarith [Nat.zero_le ((2:ℕ)^(12*b)), Nat.zero_le (k*fsW b*2^(12*b))]

end LSZTightCycles.GeneralCycle
