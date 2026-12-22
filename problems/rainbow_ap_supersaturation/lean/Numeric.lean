module

public import problems.rainbow_ap_supersaturation.lean.BadBound

@[expose] public section

namespace RainbowAmplification
open Finset
theorem numeric_conditions (B n : ℕ) (hB : 4096≤B) (hnlo : B^20≤n) (hnhi : n≤B^21) :
    let Q:=B^12
    let R:=B^11
    let L:=B^28
    let k:=24
    let M:=k*L+3*n
    0<L ∧ 0<Q ∧ 0<n ∧
    10*Q<3*n ∧ 3*n<R^2 ∧
    ((Q:ℝ)^2)*((Q:ℝ)^2/L)^k*(2*((Q:ℝ)*n)^2)≤1 ∧
    48*(Q:ℝ)*(1+2*(n:ℝ)*M)/(n:ℝ)^2 + n ≤ 3*(R:ℝ)^2 := by
  dsimp only
  have hb : (4096:ℝ)≤B := by exact_mod_cast hB
  have bpos : 0<(B:ℝ) := by linarith
  have bone : 1≤(B:ℝ) := by linarith
  have hnlo' : (B:ℝ)^20≤n := by exact_mod_cast hnlo
  have hnhi' : (n:ℝ)≤(B:ℝ)^21 := by exact_mod_cast hnhi
  have npos : 0<(n:ℝ) := lt_of_lt_of_le (by positivity) hnlo'
  have bpow (a b : ℕ) (hab : a≤b) : (B:ℝ)^a≤(B:ℝ)^b :=
    pow_le_pow_right₀ bone hab
  have hM : (24*(B:ℝ)^28+3*(n:ℝ))≤25*(B:ℝ)^28 := by
    have hh : (3:ℝ)≤(B:ℝ)^7 := hb.trans (by simpa using bpow 1 7 (by decide)) |>.trans' (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hh (show 0≤(B:ℝ)^21 by positivity)
    rw [←pow_add] at hmul
    norm_num at hmul
    nlinarith only [hmul,hnhi']
  have hnB : (1:ℝ)≤(n:ℝ)*(B:ℝ)^28 := by
    have hn' : 1≤(n:ℝ) := (by exact_mod_cast Nat.pos_of_ne_zero (show n≠0 by exact_mod_cast npos.ne'))
    exact one_le_mul_of_one_le_of_one_le hn' (by exact one_le_pow₀ bone)
  refine ⟨by positivity,by positivity,by exact_mod_cast npos,?_,?_,?_,?_⟩
  · have hh : (10:ℝ)<(B:ℝ)^8 := (by norm_num : (10:ℝ)<4096).trans_le
        (hb.trans (by simpa using bpow 1 8 (by decide)))
    have hm := mul_lt_mul_of_pos_right hh (show 0<(B:ℝ)^12 by positivity)
    rw [←pow_add] at hm
    norm_num at hm
    exact_mod_cast (show 10*(B:ℝ)^12<3*(n:ℝ) by nlinarith only [hm,hnlo',npos])
  · have hh : (3:ℝ)<B := by linarith
    have hm := mul_lt_mul_of_pos_right hh (show 0<(B:ℝ)^21 by positivity)
    rw [←pow_succ'] at hm
    exact_mod_cast (show 3*(n:ℝ)<((B:ℝ)^11)^2 by
      rw [←pow_mul]; nlinarith only [hm,hnhi'])
  · push_cast
    calc
      _ ≤ ((B:ℝ)^12)^2*(((B:ℝ)^12)^2/(B:ℝ)^28)^24*(2*((B:ℝ)^12*(B:ℝ)^21)^2) := by
        gcongr
      _ = 2/(B:ℝ)^6 := by field_simp [bpos.ne']
      _ ≤ 1 := by
        apply (div_le_iff₀ (by positivity : 0<(B:ℝ)^6)).mpr
        have hh : (2:ℝ)≤(B:ℝ)^6 := (by norm_num : (2:ℝ)≤4096).trans
          (hb.trans (by simpa using bpow 1 6 (by decide)))
        linarith
  · push_cast
    have hnum : 1+2*(n:ℝ)*(24*(B:ℝ)^28+3*n)≤51*(n:ℝ)*(B:ℝ)^28 := by
      have hh := mul_le_mul_of_nonneg_left hM (show 0≤2*(n:ℝ) by positivity)
      nlinarith only [hh,hnB]
    have hnne : (n:ℝ)≠0 := npos.ne'
    have hbad : 48*(B:ℝ)^12*(1+2*(n:ℝ)*(24*(B:ℝ)^28+3*n))/(n:ℝ)^2≤
        2448*(B:ℝ)^20 := by
      calc
        _ ≤ 48*(B:ℝ)^12*(51*(n:ℝ)*(B:ℝ)^28)/(n:ℝ)^2 := by gcongr
        _ = 2448*(B:ℝ)^40/(n:ℝ) := by field_simp [hnne]; ring
        _ ≤ _ := by
          apply (div_le_iff₀ npos).mpr
          have hh := mul_le_mul_of_nonneg_left hnlo' (show 0≤2448*(B:ℝ)^20 by positivity)
          nlinarith only [hh]
    have hh : (2448:ℝ)≤B := by linarith
    have hm := mul_le_mul_of_nonneg_right hh (show 0≤(B:ℝ)^20 by positivity)
    rw [←pow_succ'] at hm
    norm_num at hm
    have he := bpow 21 22 (by decide)
    rw [←pow_mul]
    norm_num
    nlinarith only [hbad,hnhi',hm,he,show 0≤(B:ℝ)^22 by positivity]
end RainbowAmplification
