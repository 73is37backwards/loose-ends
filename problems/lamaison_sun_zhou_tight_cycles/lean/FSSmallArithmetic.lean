module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeData
@[expose] public section
namespace LSZTightCycles.GeneralCycle

/-- All generous small-divisor margins needed by the finite construction.
The proof works with absolute integer constants. -/
theorem fsSmall_margins {b k d K N : ℕ} (h : fsSlab b k)
    (hd : 2 ≤ d) (hdM : d < fsM b) (hk : k=d*K)
    (hKN : K < N) ( _hNK : N < 2*K) :
    1000*(fsL b+2^b+1)<fsM b ∧
    1000*(d*(fsL b+2^b+1)+fsM b)<N ∧
    10^26*(10000*k*(fsM b+d*(fsL b+2^b+1)))≤k*k ∧
    1000*(fsM b+d*(fsL b+2^b+1))<k := by
  let P := 2^b
  have hp : 10^30≤P := by
    have H : 2^100≤2^b := Nat.pow_le_pow_right (by omega) (by have := h.1; omega)
    norm_num at H ⊢
    omega
  have hp1 : 2≤P := by omega
  have hM : fsM b=P^40 := by
    unfold fsM P
    rw [←pow_mul]
    congr 1; omega
  have hR : fsR b=P^2 := by
    unfold fsR P
    rw [←pow_mul]
    congr 1; omega
  have hkP : P^120≤k := by
    have H := h.2.1
    unfold P
    rw [←pow_mul]
    simpa [Nat.mul_comm] using H
  have hL : fsL b+P+1≤P^3 := by
    unfold fsL fsH
    rw [hR]
    nlinarith
  have hPK : P^80≤K := by
    have H : P^40*P^80=P^120 := by rw [←pow_add]
    by_contra! hbad
    have H1 : d*K < P^40*P^80 := by
      calc
        d*K < d*P^80 := Nat.mul_lt_mul_of_pos_left hbad (by omega)
        _ ≤ P^40*P^80 := Nat.mul_le_mul_right _ (by rw [←hM]; exact hdM.le)
    omega
  have hD : d*(fsL b+P+1)+fsM b ≤ P^44 := by
    have H1 : d*(fsL b+P+1)≤P^40*P^3 := Nat.mul_le_mul (by simpa [hM] using hdM.le) hL
    have H2 : P^40*P^3=P^43 := by rw [←pow_add]
    rw [H2] at H1
    rw [hM]
    have H3 : P^40≤P^43 := Nat.pow_le_pow_right (by omega) (by omega)
    have H4 : P^43*P=P^44 := by rw [←pow_succ]
    calc
      _ ≤ P^43+P^40 := by omega
      _ ≤ P^43*2 := by omega
      _ ≤ P^43*P := Nat.mul_le_mul_left _ hp1
      _ = _ := H4
  have Hbig : 1000*P^44<P^80 := by
    have H1 : P^44*P^36=P^80 := by rw [←pow_add]
    have H2 : 1000<P^36 := by
      have := Nat.pow_le_pow_right (by omega : 0<P) (by omega : 1≤36)
      simp only [pow_one] at this
      omega
    rw [←H1,Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left H2 (by positivity)
  have Hsmall : 1000*P^3<P^40 := by
    have H1 : P^3*P^37=P^40 := by rw [←pow_add]
    have H2 : 1000<P^37 := by
      have := Nat.pow_le_pow_right (by omega : 0<P) (by omega : 1≤37)
      simp only [pow_one] at this
      omega
    rw [←H1,Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left H2 (by positivity)
  have Hbudget : 10^30*P^44≤P^120 := by
    have H1 : P^44*P^76=P^120 := by rw [←pow_add]
    have H2 : P≤P^76 := by
      simpa using Nat.pow_le_pow_right (by omega : 0<P) (by omega : 1≤76)
    rw [←H1,Nat.mul_comm (10^30)]
    exact Nat.mul_le_mul_left _ (hp.trans H2)
  have Hpow : P^80≤P^120 := Nat.pow_le_pow_right (by omega : 0<P) (by omega)
  change 1000*(fsL b+P+1)<fsM b ∧
    1000*(d*(fsL b+P+1)+fsM b)<N ∧
    10^26*(10000*k*(fsM b+d*(fsL b+P+1)))≤k*k ∧
    1000*(fsM b+d*(fsL b+P+1))<k
  refine ⟨?_,?_,?_,?_⟩
  · rw [hM]
    exact (Nat.mul_le_mul_left _ hL).trans_lt Hsmall
  · exact (Nat.mul_le_mul_left _ hD).trans_lt (Hbig.trans_le (hPK.trans hKN.le))
  · calc
      _ = k*(10^30*(fsM b+d*(fsL b+P+1))) := by ring
      _ ≤ k*(10^30*P^44) := by gcongr; omega
      _ ≤ k*k := Nat.mul_le_mul_left _ (Hbudget.trans hkP)
  · calc
      _ ≤ 1000*P^44 := by gcongr; omega
      _ < P^80 := Hbig
      _ ≤ k := Hpow.trans hkP

end LSZTightCycles.GeneralCycle
