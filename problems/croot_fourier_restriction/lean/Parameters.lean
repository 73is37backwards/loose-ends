module

public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section


namespace CrootRestriction

/-- A binary block whose half-dimension is odd, with size within a factor 16
of the modulus. -/
theorem exists_odd_dimension {p : ℕ} (hp : 4≤p) :
    ∃ m : ℕ, Odd m ∧ 0<m ∧ 2^(2*m)≤p ∧ p<16*2^(2*m) := by
  let n := Nat.log 2 p
  let k := (n-2)/4
  let m := 2*k+1
  have hn : 2≤n := Nat.le_log_of_pow_le (by decide : 1<2) hp
  have hmlo : 2*m≤n := by dsimp [m,k]; omega
  have hmhi : n+1≤2*m+4 := by dsimp [m,k]; omega
  refine ⟨m,⟨k,by rfl⟩,by dsimp [m];omega,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0<2) hmlo).trans
      (Nat.pow_log_le_self 2 (by omega))
  · calc
      p < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) p
      _ ≤ 2^(2*m+4) := Nat.pow_le_pow_right (by decide : 0<2) hmhi
      _ = 16*2^(2*m) := by rw [pow_add]; norm_num; ring

/-- Uniform numerical bounds needed for Problem 7.7.  The deliberately generous
logarithmic threshold avoids asymptotic notational ambiguities. -/
theorem croot_parameters_of_log {p : ℕ} (hp : 0<p)
    (hlog : (32768:ℝ)≤ Real.log (p:ℝ)) :
    ∃ m : ℕ, Odd m ∧ 0<m ∧ 2^(2*m)≤p ∧ p<16*2^(2*m) ∧
      (7/8:ℝ)^m < Real.exp (-Real.sqrt (Real.log (p:ℝ))) ∧
      (2^(2*m):ℝ)/2 > (p:ℝ)/Real.log (p:ℝ) ∧
      (2^(2*m):ℝ)/(2*(2*(m:ℝ)-1)) >
        (p:ℝ)/(Real.log (p:ℝ))^5 * (32*(2*(m:ℝ))*(1+Real.log (p:ℝ))^2) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hp4 : 4≤p := by
    by_contra! h
    have hR : (p:ℝ)<4 := by exact_mod_cast h
    linarith [Real.log_le_sub_one_of_pos hpR]
  obtain ⟨m,hmOdd,hmPos,hQ,hpQ⟩:=exists_odd_dimension hp4
  let L := Real.log (p:ℝ)
  let D := 2*(m:ℝ)
  let Q : ℝ := 2^(2*m)
  have hL : (32768:ℝ)≤L := hlog
  have hLpos : 0<L := by linarith
  have hmR : (0:ℝ)<m := by exact_mod_cast hmPos
  have hmR1 : (1:ℝ)≤m := by exact_mod_cast hmPos
  have hD1 : 1<D := by dsimp [D];linarith
  have hDpos : 0<D := by linarith
  have hQR : Q≤(p:ℝ) := by dsimp [Q]; exact_mod_cast hQ
  have hQpos : 0<Q := by dsimp [Q];positivity
  have hpQR : (p:ℝ)<16*Q := by dsimp [Q]; exact_mod_cast hpQ
  have hlog2half : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2one : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
  have hlogQ : Real.log Q = D*Real.log 2 := by
    unfold Q D
    rw [Real.log_pow]
    push_cast
    ring
  have he : 16*Q=(2:ℝ)^(2*m+4) := by
    dsimp [Q]
    rw [pow_add]; norm_num; ring
  have hlo : D*Real.log 2≤L := by
    have H:=Real.log_le_log hQpos hQR
    rwa [hlogQ] at H
  have hhi : L<(D+4)*Real.log 2 := by
    have H:=Real.log_lt_log hpR hpQR
    rw [he,Real.log_pow] at H
    push_cast at H
    exact H
  have hDle : D≤2*L := by
    have H:=mul_le_mul_of_nonneg_left hlog2half hDpos.le
    linarith
  have hDlo : L<D+4 := by
    exact hhi.trans_le (mul_le_of_le_one_right (by linarith) hlog2one)
  have hmq : L/4≤(m:ℝ) := by dsimp [D] at hDlo; linarith
  have hsqrt : Real.sqrt L < L/32 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    nlinarith [mul_pos (show 0<L-1024 by linarith) hLpos]
  have hdecay : (7/8:ℝ)^m < Real.exp (-Real.sqrt L) := by
    have hbase : (7/8:ℝ)≤Real.exp (-(1/8:ℝ)) := by
      linarith [Real.add_one_le_exp (-(1/8:ℝ))]
    calc
      _ ≤ (Real.exp (-(1/8:ℝ)))^m := pow_le_pow_left₀ (by norm_num) hbase m
      _ = Real.exp ((m:ℝ)*(-(1/8:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ < _ := Real.exp_lt_exp.mpr (by linarith)
  have hmass : (p:ℝ)/L < Q/2 := by
    apply (div_lt_iff₀ hLpos).mpr
    have hc : (32:ℝ)*(Q/2)<L*(Q/2) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    linarith
  have hsq : (1+L)^2≤(2*L)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hconst : 32*D*(1+L)^2≤256*L^3 := by
    calc
      _ ≤ 32*(2*L)*(2*L)^2 :=
        mul_le_mul (by gcongr) hsq (by positivity) (by positivity)
      _ = _ := by ring
  have hratio : (256:ℝ)/L^2 < 1/(64*L) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_pos (show 0<L-16384 by linarith) hLpos]
  have hsmall : (p:ℝ)/L^5*(32*D*(1+L)^2)<(p:ℝ)/(64*L) := by
    calc
      _ ≤ (p:ℝ)/L^5*(256*L^3) := mul_le_mul_of_nonneg_left hconst (by positivity)
      _ = (p:ℝ)*(256/L^2) := by field_simp
      _ < (p:ℝ)*(1/(64*L)) := mul_lt_mul_of_pos_left hratio hpR
      _ = _ := by ring
  have hlarge : (p:ℝ)/(64*L) < Q/(2*(D-1)) := by
    apply (div_lt_div_iff₀ (by positivity) (by linarith)).mpr
    calc
      _ ≤ (p:ℝ)*(4*L) := mul_le_mul_of_nonneg_left (by linarith) hpR.le
      _ = (64*L)*((p:ℝ)/16) := by ring
      _ < Q*(64*L) := by
        rw [mul_comm Q (64*L)]
        exact mul_lt_mul_of_pos_left (show (p:ℝ)/16<Q by linarith) (by positivity)
  exact ⟨m,hmOdd,hmPos,hQ,hpQ,hdecay,hmass,hsmall.trans hlarge⟩

/-- A fixed explicit threshold, stated symbolically. -/
theorem croot_parameters {p:ℕ} (hp:2^(2^20:ℕ)≤p) :
    ∃ m : ℕ, Odd m ∧ 0<m ∧ 2^(2*m)≤p ∧ p<16*2^(2*m) ∧
      (7/8:ℝ)^m < Real.exp (-Real.sqrt (Real.log (p:ℝ))) ∧
      (2^(2*m):ℝ)/2 > (p:ℝ)/Real.log (p:ℝ) ∧
      (2^(2*m):ℝ)/(2*(2*(m:ℝ)-1)) >
        (p:ℝ)/(Real.log (p:ℝ))^5 * (32*(2*(m:ℝ))*(1+Real.log (p:ℝ))^2) := by
  have hp0 : 0<p := (Nat.pow_pos (by decide : 0<2)).trans_le hp
  have hR : (2:ℝ)^(2^20:ℕ)≤(p:ℝ) := by
    have H : ((2^(2^20:ℕ):ℕ):ℝ)≤(p:ℝ) := Nat.cast_le.mpr hp
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using H
  have H := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) (2^20:ℕ)) hR
  rw [Real.log_pow] at H
  apply croot_parameters_of_log hp0
  have hlarge : (32768:ℝ)≤((2^20:ℕ):ℝ)*Real.log 2 := by
    norm_num
    linarith [Real.log_two_gt_d9]
  exact hlarge.trans H

#print axioms exists_odd_dimension
#print axioms croot_parameters_of_log
#print axioms croot_parameters
end CrootRestriction
