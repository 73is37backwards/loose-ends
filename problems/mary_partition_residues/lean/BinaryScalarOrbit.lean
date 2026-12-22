module

public import problems.mary_partition_residues.lean.AllOrder
public import problems.mary_partition_residues.lean.OddAryArithmetic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace BinaryScalar

/-- A number 9 modulo 16 generates the entire subgroup 1 modulo 8
at every precision 2^L. -/
theorem beta_cover {β L z : ℕ} (hβ : β%16=9) (hL : 3≤L) (hz : z%8=1) :
    ∃ k>0, β^k≡z [MOD 2^L] := by
  let C := (β-1)/8
  let d := 2^(L-3)
  have hC : β=1+8*C := by dsimp [C]; omega
  have hCo : Odd C := by
    apply Nat.odd_iff.mpr
    dsimp [C]
    omega
  have hd : 0<d := by dsimp [d]; positivity
  have hde : 8*d=2^L := by
    dsimp [d]
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(L-3)=L by omega]
  have hsup : SmoothOdd.Supported 8 d := by
    intro p hp hpd
    exact dvd_trans (hp.dvd_of_dvd_pow hpd) (by decide : 2∣8)
  have hcop : d.Coprime C := ((Nat.coprime_two_left.mpr hCo).pow_left _)
  let q := z/8
  have hq : z=1+8*q := by dsimp [q]; omega
  obtain ⟨k,hk,hpow⟩ := AllSmooth.powers_cover_positive (m:=8) (d:=d) (C:=C)
    (by decide) (by decide) hd hsup hcop q
  exact ⟨k,hk,by rw [←hC,←hq,hde] at hpow; exact hpow⟩

/-- Combining α≡−1 modulo 8 with β generates both congruence classes ±1. -/
theorem scalar_cover {α β L z : ℕ} (hα : α%8=7) (hβ : β%16=9) (hL : 3≤L)
    (hz : z%8=1 ∨ z%8=7) :
    ∃ i k, i≤1 ∧ 0<k ∧ α^i*β^k ≡ z [MOD 2^L] := by
  rcases hz with hz|hz
  · obtain ⟨k,hk,hpow⟩ := beta_cover hβ hL hz
    exact ⟨0,k,by omega,hk,by simpa using hpow⟩
  · have hao : Odd α := Nat.odd_iff.mpr (by omega)
    have hcop : α.Coprime (2^L) := (Nat.coprime_two_right.mpr hao).pow_right _
    obtain ⟨u,hu⟩ := OddAryArithmetic.affine_witness (2^L) α 0 z (by positivity) hcop
    rw [add_zero] at hu
    have hu8 := hu.of_dvd (show 8∣2^L from by rw [show (8:ℕ)=2^3 by decide]; exact pow_dvd_pow _ hL)
    have hαu8 : α*u≡α*1 [MOD 8] := hu8.trans (by
      change z%8=(α*1)%8
      rw [mul_one,hz,hα])
    have hcop8 : α.Coprime 8 := (Nat.coprime_two_right.mpr hao).pow_right 3
    have hu1 : u%8=1 := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hcop8) hαu8
    obtain ⟨k,hk,hpow⟩ := beta_cover hβ hL hu1
    exact ⟨1,k,by omega,hk,by simpa using (hpow.mul_left α).trans hu⟩

/-- All residues with the same exact power-of-two divisor and compatible
odd part modulo eight are attained by scalar powers. -/
theorem terminal_cover {α β L d f r : ℕ} (hα:α%8=7) (hβ:β%16=9) (hL:3≤L)
    (_hd:0<d) (hf:d∣f) (hr:d∣r) (hfo:Odd (f/d))
    (hmatch : (r/d)%8=(f/d)%8 ∨ (r/d)%8=(7*(f/d))%8) :
    ∃ i k, i≤1 ∧ 0<k ∧ f*(α^i*β^k)≡r [MOD d*2^L] := by
  let u := f/d
  let v := r/d
  have hu : d*u=f := Nat.mul_div_cancel' hf
  have hv : d*v=r := Nat.mul_div_cancel' hr
  have hcop : u.Coprime (2^L) := (Nat.coprime_two_right.mpr hfo).pow_right _
  obtain ⟨z,hz⟩ := OddAryArithmetic.affine_witness (2^L) u 0 v (by positivity) hcop
  rw [add_zero] at hz
  have hz8 := hz.of_dvd (show 8∣2^L from by rw [show (8:ℕ)=2^3 by decide]; exact pow_dvd_pow _ hL)
  have hcop8 : u.Coprime 8 := (Nat.coprime_two_right.mpr hfo).pow_right 3
  have hzm : z%8=1 ∨ z%8=7 := by
    rcases hmatch with h|h
    · have h' : u*z≡u*1 [MOD 8] := hz8.trans (by
        change v%8=(u*1)%8
        rw [mul_one]; exact h)
      exact Or.inl (Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hcop8) h')
    · have h' : u*z≡u*7 [MOD 8] := hz8.trans (by
        change v%8=(u*7)%8
        rw [mul_comm u 7]; exact h)
      exact Or.inr (Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hcop8) h')
  obtain ⟨i,k,hi,hk,hpow⟩ := scalar_cover hα hβ hL hzm
  have hh := ((hpow.mul_left u).trans hz).mul_left' d
  rw [←mul_assoc,hu,hv] at hh
  exact ⟨i,k,hi,hk,hh⟩

/-- Pure arithmetic selection from the four terminal multipliers. -/
theorem select_terminal {a α β r : ℕ} (ha : 4≤a) (hα:α%8=7) (hβ:β%16=9)
    (f : Fin 4→ℕ)
    (hf0:f 0%16=10) (hf1:f 1%16=14) (hf2:f 2%32=4) (hf3:f 3%32=12)
    (hr:2∣r) (hr8:r%8≠0) :
    ∃ j : Fin 4, ∃ i k, i≤1 ∧ 0<k ∧ f j*(α^i*β^k)≡r [MOD 2^(a+1)] := by
  have hr2 := Nat.mod_eq_zero_of_dvd hr
  by_cases hr4 : r%4=2
  · have hro : Odd (r/2) := Nat.odd_iff.mpr (by omega)
    have hcases : r/2%8=1 ∨ r/2%8=3 ∨ r/2%8=5 ∨ r/2%8=7 := by
      have hh := Nat.odd_iff.mp hro
      omega
    let j : Fin 4 := if r/2%8=3 ∨ r/2%8=5 then 0 else 1
    have hj : f j%16=10 ∨ f j%16=14 := by
      dsimp [j]
      split
      · exact Or.inl hf0
      · exact Or.inr hf1
    have hfd : 2∣f j := Nat.dvd_of_mod_eq_zero (by omega)
    have hfo : Odd (f j/2) := Nat.odd_iff.mpr (by omega)
    have hmatch : r/2%8=(f j/2)%8 ∨ r/2%8=(7*(f j/2))%8 := by
      have hfj0 : j=0→(f j/2)%8=5 := by intro h; rw [h]; omega
      have hfj1 : j=1→(f j/2)%8=7 := by intro h; rw [h]; omega
      by_cases h : r/2%8=3 ∨ r/2%8=5
      · have hj0 : j=0 := by simp [j,h]
        rw [hfj0 hj0]
        omega
      · have hj1 : j=1 := by simp [j,h]
        rw [hfj1 hj1]
        omega
    obtain ⟨i,k,hi,hk,hpow⟩ := terminal_cover hα hβ (by omega : 3≤a)
      (by decide : 0<2) hfd hr hfo hmatch
    exact ⟨j,i,k,hi,hk,by simpa only [pow_succ',Nat.mul_comm] using hpow⟩
  · have hr4' : 4∣r := Nat.dvd_of_mod_eq_zero (by omega)
    have hro : Odd (r/4) := Nat.odd_iff.mpr (by omega)
    have hcases : r/4%8=1 ∨ r/4%8=3 ∨ r/4%8=5 ∨ r/4%8=7 := by
      have hh := Nat.odd_iff.mp hro
      omega
    let j : Fin 4 := if r/4%8=1 ∨ r/4%8=7 then 2 else 3
    have hj : f j%32=4 ∨ f j%32=12 := by
      dsimp [j]
      split
      · exact Or.inl hf2
      · exact Or.inr hf3
    have hfd : 4∣f j := Nat.dvd_of_mod_eq_zero (by omega)
    have hfo : Odd (f j/4) := Nat.odd_iff.mpr (by omega)
    have hmatch : r/4%8=(f j/4)%8 ∨ r/4%8=(7*(f j/4))%8 := by
      have hfj2 : j=2→(f j/4)%8=1 := by intro h; rw [h]; omega
      have hfj3 : j=3→(f j/4)%8=3 := by intro h; rw [h]; omega
      by_cases h : r/4%8=1 ∨ r/4%8=7
      · have hj2 : j=2 := by simp [j,h]
        rw [hfj2 hj2]
        omega
      · have hj3 : j=3 := by simp [j,h]
        rw [hfj3 hj3]
        omega
    obtain ⟨i,k,hi,hk,hpow⟩ := terminal_cover hα hβ (by omega : 3≤a-1)
      (by decide : 0<4) hfd hr4' hfo hmatch
    rw [show (4:ℕ)*2^(a-1)=2^(a+1) by rw [show 4=2^2 by decide,←pow_add,show 2+(a-1)=a+1 by omega]] at hpow
    exact ⟨j,i,k,hi,hk,hpow⟩

end BinaryScalar
