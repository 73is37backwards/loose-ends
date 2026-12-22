module

public import problems.mary_partition_residues.lean.MaryEffective

@[expose] public section

namespace Mary
open EvenAry Finset

/-- Two appended digits m-2 followed by L zeros. -/
def doubleEffective (m : ℕ) (hm : 2≤m) (L : ℕ) : ℕ :=
  block m hm (m^L*(m*(m-2)+(m-2)))

theorem zero_prefix_mod (m : ℕ) (hm : 2≤m) (d : ℕ) (hdm : d∣m) (t : ℕ) :
    Prefix (block m hm) (m*t) ≡ tri m*Prefix (block m hm) t [MOD d] := by
  have h := prefix_square_digit m hm d (dvd_mul_of_dvd_left hdm m) t 1 ⟨by omega,by omega⟩
  simpa [tri] using h

/-- For d|m and d|c², two zeros clear the prefix modulo d and the first coordinate
is unchanged by any further zeros. -/
theorem two_zero_stable (m : ℕ) (hm : 2≤m) (d : ℕ) (hdm : d∣m)
    (hc : d∣tri m*tri m) (t k : ℕ) :
    block m hm (m^(k+2)*t) ≡ block m hm t + m*(1+tri m)*Prefix (block m hm) t [MOD m*d] ∧
    Prefix (block m hm) (m^(k+2)*t) ≡ 0 [MOD d] := by
  induction k with
  | zero =>
    rw [show m^(0+2)*t=m*(m*t) by ring]
    have hs := zero_prefix_mod m hm d hdm t
    have hs2 := (zero_prefix_mod m hm d hdm (m*t)).trans (hs.mul_left (tri m))
    have hz : tri m*(tri m*Prefix (block m hm) t) ≡ 0 [MOD d] := by
      rw [← mul_assoc]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hc _)
    refine ⟨?_,hs2.trans hz⟩
    rw [EvenAry.block_base hm (block_succ m hm) (m*t),
        EvenAry.block_base hm (block_succ m hm) t]
    have h := (hs.mul_left' m).add (Nat.ModEq.refl
      (m*Prefix (block m hm) t + block m hm t))
    convert h using 1; ring
  | succ k ih =>
    rw [show m^(k+1+2)*t=m*(m^(k+2)*t) by
      rw [show k+1+2=k+2+1 by omega,pow_succ]; ring]
    have hs := zero_prefix_mod m hm d hdm (m^(k+2)*t)
    refine ⟨?_,hs.trans (by simpa using ih.2.mul_left (tri m))⟩
    rw [EvenAry.block_base hm (block_succ m hm)]
    simpa using (ih.2.mul_left' m).add ih.1

theorem double_initial_block (m : ℕ) (hm : 3≤m) :
    block m (by omega) (m*(m-2)+(m-2)) =
      (m-1)*(m-1)+m*tri (m-2) := by
  rw [show m-2=m-1-1 by omega]
  rw [block_digit m (by omega) (m-1-1) (m-1) (by omega),
      one_digit_block m (by omega) (m-1) (by omega),
      one_digit_prefix m (by omega) (m-1) (by omega)]

theorem double_initial_prefix (m : ℕ) (hm : 3≤m) (d : ℕ) (hdm : d∣m) :
    Prefix (block m (by omega)) (m*(m-2)+(m-2)) ≡
      (tri m+(m-1))*tri (m-2) [MOD d] := by
  rw [show m-2=m-1-1 by omega]
  have h := prefix_square_digit m (by omega) d (dvd_mul_of_dvd_left hdm m)
    (m-1-1) (m-1) (by omega)
  rw [one_digit_block m (by omega) (m-1) (by omega),
      one_digit_prefix m (by omega) (m-1) (by omega)] at h
  have hz : m*(m-1-1)*tri (m-1-1) ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdm _) _)
  have heq : (tri m+m*(m-1-1))*tri (m-1-1)+tri (m-1-1)*(m-1) =
      (tri m+(m-1))*tri (m-1-1)+m*(m-1-1)*tri (m-1-1) := by ring
  rw [heq] at h
  exact h.trans (by simpa using (Nat.ModEq.refl ((tri m+(m-1))*tri (m-1-1))).add hz)

theorem double_effective_mod_add (m : ℕ) (hm : 3≤m) (d : ℕ) (hdm : d∣m)
    (hc : d∣tri m*tri m) (L : ℕ) (hL : 2≤L) :
    doubleEffective m (by omega) L+2*m ≡ 1 [MOD m*d] := by
  unfold doubleEffective
  rw [show L=L-2+2 by omega]
  have h := (two_zero_stable m (by omega) d hdm hc (m*(m-2)+(m-2)) (L-2)).1
  have hp' := ((double_initial_prefix m hm d hdm).mul_left (1+tri m)).mul_left' m
  have hB := double_initial_block m hm
  rw [hB] at h
  have hh := h.trans ((Nat.ModEq.refl ((m-1)*(m-1)+m*tri (m-2))).add
    (by simpa [mul_assoc] using hp'))
  have hsum : (m-1)*(m-1)+m*tri (m-2)+
      m*(1+tri m)*((tri m+(m-1))*tri (m-2))+2*m =
      1+m*m+m*((tri m*tri m+m*(1+tri m))*tri (m-2)) := by
    have hm1 : m-1+1=m := by omega
    -- eliminate subtractions using m-1 as local variable through linear combination
    calc
      _ = (m-1)*(m-1)+2*m+
          m*((1+(1+tri m)*(tri m+(m-1)))*tri (m-2)) := by ring
      _ = _ := by
        have h1 : (m-1)*(m-1)+2*m=1+m*m := by nlinarith
        have h2 : 1+(1+tri m)*(tri m+(m-1)) = tri m*tri m+m*(1+tri m) := by
          calc
            _ = tri m*tri m+(m-1+1)*(1+tri m) := by ring
            _ = _ := by rw [hm1]
        rw [h1,h2]
  have hdiv : d ∣ m + (tri m*tri m+m*(1+tri m))*tri (m-2) :=
    dvd_add hdm (dvd_mul_of_dvd_left (dvd_add hc (dvd_mul_of_dvd_left hdm _)) _)
  have hz : m*(m+(tri m*tri m+m*(1+tri m))*tri (m-2)) ≡ 0 [MOD m*d] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left _ hdiv)
  refine (hh.add (Nat.ModEq.refl (2*m))).trans ?_
  rw [← mul_assoc m (1+tri m),hsum]
  simpa [mul_add,add_assoc] using (Nat.ModEq.refl 1).add hz

theorem double_effective_odd (m : ℕ) (hm : 3≤m) (p : ℕ) (hp : Odd p) (hpm : p∣m)
    (L : ℕ) (hL : 2≤L) :
    doubleEffective m (by omega) L+2*m ≡ 1 [MOD m*p] := by
  exact double_effective_mod_add m hm p hpm (dvd_mul_of_dvd_left (odd_dvd_tri hp hpm) _) L hL

theorem tri_even_of_four_dvd (m : ℕ) (hm : 4∣m) : 2∣tri m := by
  obtain ⟨w,hw⟩ := hm
  rw [hw,tri_eq_half,show 4*w*(4*w+1)=2*(2*w*(4*w+1)) by ring,Nat.mul_comm 2,
      Nat.mul_div_cancel _ (by decide : 0<2)]
  exact dvd_mul_of_dvd_left (dvd_mul_right 2 w) _

theorem double_effective_four (m : ℕ) (hm : 3≤m) (h4 : 4∣m)
    (L : ℕ) (hL : 2≤L) :
    doubleEffective m (by omega) L ≡ 1+2*m [MOD 4*m] := by
  have hc : 4 ∣ tri m*tri m := by
    obtain ⟨v,hv⟩ := tri_even_of_four_dvd m h4
    refine ⟨v*v,?_⟩
    rw [hv]
    ring
  have h := double_effective_mod_add m hm 4 h4 hc L hL
  rw [mul_comm m 4] at h
  have h' := h.add (Nat.ModEq.refl (2*m))
  have hz : doubleEffective m (by omega) L + 2*m+2*m ≡
      doubleEffective m (by omega) L [MOD 4*m] := by
    rw [show doubleEffective m (by omega) L+2*m+2*m =
      doubleEffective m (by omega) L+4*m by ring]
    simp [Nat.ModEq]
  exact hz.symm.trans h'

theorem effective_two_mod (m : ℕ) (hm : 3≤m) (h4 : 4∣m) (L : ℕ) (hL : 1≤L) :
    effective m (by omega) L 2 ≡ 2+m [MOD 2*m] := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [effective_succ]
    by_cases h : L=0
    · subst L
      unfold effective
      rw [pow_zero,one_mul,one_digit_block m (by omega) 2 (by omega),
        one_digit_prefix m (by omega) 2 (by omega)]
      simp [tri,Nat.ModEq]
    · have hL' : 1≤L := by omega
      have hindex : m^L*(2-1)=m*(m^(L-1)*(2-1)) := by
        conv_lhs => rw [show L=L-1+1 by omega,pow_succ]
        ring
      have hd : 2∣m := dvd_trans (by decide : 2∣4) h4
      have hp := zero_prefix_mod m (by omega) 2 hd (m^(L-1)*(2-1))
      have hc : tri m ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (tri_even_of_four_dvd m h4)
      have hz := hp.trans (by simpa using hc.mul_right (Prefix (block m (by omega)) (m^(L-1)*(2-1))))
      have hz' : m*Prefix (block m (by omega)) (m^L*(2-1)) ≡ 0 [MOD 2*m] := by
        rw [hindex,mul_comm 2 m]
        simpa using hz.mul_left' m
      simpa using (ih hL').add hz'

theorem effective_two_dvd (m : ℕ) (hm : 3≤m) (h4 : 4∣m) (L : ℕ) (hL : 1≤L) :
    2 ∣ effective m (by omega) L 2 := by
  have hd : 2∣m := dvd_trans (by decide : 2∣4) h4
  have h := (effective_two_mod m hm h4 L hL).of_dvd (dvd_mul_right 2 m)
  exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_refl 2) hd)))

theorem effective_two_quotient (m : ℕ) (hm : 3≤m) (h4 : 4∣m) (L : ℕ) (hL : 1≤L) :
    effective m (by omega) L 2 / 2 ≡ 1+m/2 [MOD m] := by
  have hd : 2∣m := dvd_trans (by decide : 2∣4) h4
  have hdiv := effective_two_dvd m hm h4 L hL
  have h : 2*(effective m (by omega) L 2 / 2) ≡ 2*(1+m/2) [MOD 2*m] := by
    rw [Nat.mul_div_cancel' hdiv,mul_add,mul_one,Nat.mul_div_cancel' hd]
    exact effective_two_mod m hm h4 L hL
  have hc := h.cancel_left_div_gcd (by omega : 0<2*m)
  rw [Nat.gcd_eq_right (dvd_mul_right 2 m),mul_comm 2 m,Nat.mul_div_cancel _ (by decide : 0<2)] at hc
  exact hc

theorem half_plus_one_coprime (m : ℕ) (h4 : 4∣m) : (1+m/2).Coprime m := by
  obtain ⟨w,hw⟩ := h4
  rw [hw,show 4*w=2*(2*w) by ring,mul_comm 2 (2*w),Nat.mul_div_cancel _ (by decide : 0<2)]
  have hodd : Odd (1+2*w) := ⟨w,by omega⟩
  have hd : (1+2*w).Coprime 2 := Nat.coprime_two_right.mpr hodd
  have hq : (1+2*w).Coprime (2*w) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h := Nat.gcd_dvd_left (1+2*w) (2*w)
    have h' := Nat.gcd_dvd_right (1+2*w) (2*w)
    have h'' : Nat.gcd (1+2*w) (2*w) ∣ 1 := by
      have := Nat.dvd_sub h h'
      rw [show 1+2*w-2*w=1 by omega] at this
      exact this
    exact Nat.dvd_one.mp h''
  exact hq.mul_right hd

theorem final_two_digit (m : ℕ) (hm : 3≤m) (h4 : 4∣m) (j : ℕ)
    (hj : 1≤j ∧ j<m) (hodd : Odd j) :
    block m (by omega) (m*(m-2)+(m-j-1)) ≡ j+m [MOD 2*m] := by
  rw [block_digit m (by omega) (m-2) (m-j) (by omega),
      show m-2=m-1-1 by omega,
      one_digit_block m (by omega) (m-1) (by omega),
      one_digit_prefix m (by omega) (m-1) (by omega)]
  have hprod : (m-j)*(m-1) = m*(m-j-1)+j := by
    have h1 : m-j+j=m := by omega
    have h2 : m-j-1+1=m-j := by omega
    have h3 : m-1+1=m := by omega
    nlinarith
  rw [hprod]
  have hm4 : m%4=0 := Nat.mod_eq_zero_of_dvd h4
  have hje : (m-j-1)%2=0 := by
    obtain ⟨k,hk⟩ := hodd
    omega
  have hz : m*(m-j-1) ≡ 0 [MOD 2*m] := by
    rw [mul_comm 2 m]
    simpa using ((show m-j-1 ≡ 0 [MOD 2] from by simp [Nat.ModEq,hje]).mul_left' m)
  have ht : tri (m-1-1) ≡ 1 [MOD 2] := by
    unfold Nat.ModEq
    rw [tri_mod]
    split_ifs <;> omega
  have ht' : m*tri (m-1-1) ≡ m [MOD 2*m] := by
    rw [mul_comm 2 m]
    simpa using ht.mul_left' m
  simpa using (hz.add (Nat.ModEq.refl j)).add ht'

end Mary
