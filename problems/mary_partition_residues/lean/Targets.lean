module

public import problems.mary_partition_residues.lean.Support
public import problems.mary_partition_residues.lean.OddAryArithmetic

@[expose] public section

namespace SmoothOdd

theorem coprime_of_modeq {m d a b : ℕ} (H : Supported m d)
    (h : a ≡ b [MOD m]) (hb : b.Coprime d) : a.Coprime d := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpd
  have hpm := H p hp hpd
  have hpb : p∣b := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hpm).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa))
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hb hpb hpd)

/-- Use a zero-prefix multiplier congruent to each input digit modulo m. -/
theorem unit_witness {m d r : ℕ} {F : ℕ→ℕ} (hm : 0<m) (hd : 0<d) (H : Supported m d)
    (hF : ∀ j, 1≤j → j≤m → F j ≡ j [MOD m]) (hr : r.Coprime d) :
    ∃ j s : ℕ, 1≤j ∧ j≤m ∧ F j*(1+m*s) ≡ r [MOD m*d] := by
  let R0 := r+m*d
  have hR0 : 0<R0 := by dsimp [R0]; have := Nat.mul_pos hm hd; omega
  let j := (R0-1)%m+1
  let q0 := (R0-1)/m
  have hj : 1≤j ∧ j≤m := by
    have H := Nat.mod_lt (R0-1) hm
    dsimp [j]; omega
  have hR0j : R0=j+m*q0 := by
    have hh := Nat.mod_add_div (R0-1) m
    dsimp [j,q0]; omega
  have hR0mod : R0 ≡ r [MOD m*d] := by simp [R0,Nat.ModEq]
  have hjr : j ≡ r [MOD m] := by
    have hq0 : m*q0 ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m q0)
    have hh := (Nat.ModEq.refl j).add hq0
    rw [← hR0j] at hh
    exact (by simpa using hh.symm.trans (hR0mod.of_dvd (dvd_mul_right m d)))
  have hFr : F j ≡ r [MOD m] := (hF j hj.1 hj.2).trans hjr
  have hFc : (F j).Coprime d := coprime_of_modeq H hFr hr
  let R := r + m*d*(F j+1)
  have hRmod : R ≡ r [MOD m*d] := by
    have hh : m*d*(F j+1) ≡ 0 [MOD m*d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simp [R,Nat.ModEq]
  have hRge : F j ≤ R := by
    have hh : 1≤m*d := Nat.mul_pos hm hd
    have hh' : F j+1≤m*d*(F j+1) := by simpa using Nat.mul_le_mul_right (F j+1) hh
    dsimp [R]; omega
  have hdiv : m∣R-F j := (Nat.modEq_iff_dvd' hRge).mp (hFr.trans (hRmod.of_dvd (dvd_mul_right m d)).symm)
  let q := (R-F j)/m
  have hRq : R=F j+m*q := by
    have hh : m*q=R-F j := Nat.mul_div_cancel' hdiv
    omega
  obtain ⟨s,hs⟩ := OddAryArithmetic.affine_witness d (F j) 0 q hd hFc
  rw [add_zero] at hs
  refine ⟨j,s,hj.1,hj.2,?_⟩
  have hh : F j*(1+m*s) = F j+m*(F j*s) := by ring
  rw [hh]
  exact (((hs.mul_left' m).add_left (F j)).trans (by rwa [← hRq]))

/-- Reduce a nonunit target by one odd prime of the modulus. The local congruence
F p ≡ p (mod m*p) means F p/p is invertible modulo the smaller modulus. -/
theorem nonunit_witness {m d r : ℕ} {F : ℕ→ℕ} (hm : 0<m) (hd : 0<d) (H : Supported m d)
    (hodd : Odd d) (hFp : ∀ p : ℕ, p.Prime → p∣d → F p ≡ p [MOD m*p])
    (hn : ¬r.Coprime d) :
    ∃ p e x : ℕ, 1<p ∧ p≤m ∧ p.Prime ∧ Odd p ∧ e<d ∧ 0<e ∧ Odd e ∧
      Supported m e ∧ p*e=d ∧ F p*x ≡ r [MOD m*d] := by
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (show r.gcd d ≠ 1 from hn)
  have hpd : p∣d := hpg.trans (Nat.gcd_dvd_right r d)
  have hpr : p∣r := hpg.trans (Nat.gcd_dvd_left r d)
  have hpm := H p hp hpd
  let e := d/p
  have hpe : p*e=d := by rw [mul_comm,Nat.div_mul_cancel hpd]
  have hepos : 0<e := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
  have helt : e<d := Nat.div_lt_self hd hp.one_lt
  have hed : e∣d := ⟨p,by rw [mul_comm,hpe]⟩
  have heOdd : Odd e := Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_left hed (Nat.coprime_two_right.mpr hodd))
  have hpOdd : Odd p := Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_left hpd (Nat.coprime_two_right.mpr hodd))
  have heS : Supported m e := supported_of_dvd H hed
  have hFpd : p∣F p := by
    have h := (hFp p hp hpd).of_dvd (dvd_mul_left p m)
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  let lam := F p/p
  have hlam : p*lam=F p := by rw [mul_comm,Nat.div_mul_cancel hFpd]
  have hlam1 : lam ≡ 1 [MOD m] := by
    have h := hFp p hp hpd
    rw [← hlam,mul_comm m p] at h
    exact Nat.ModEq.mul_left_cancel' hp.ne_zero (by simpa using h)
  have hlamcop : lam.Coprime (m*e) := by
    apply Nat.coprime_of_dvd
    intro q hq hqlam hqme
    have hqm : q∣m := by
      rcases hq.dvd_mul.mp hqme with h|h
      · exact h
      · exact heS q hq h
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp ((hlam1.of_dvd hqm).symm.trans (Nat.modEq_zero_iff_dvd.mpr hqlam)))
  obtain ⟨x,hx⟩ := OddAryArithmetic.affine_witness (m*e) lam 0 (r/p) (Nat.mul_pos hm hepos) hlamcop
  rw [add_zero] at hx
  have hx' := hx.mul_left' p
  rw [show p*(m*e)=m*d by rw [← hpe]; ring,show p*(r/p)=r by rw [mul_comm,Nat.div_mul_cancel hpr],← mul_assoc,hlam] at hx'
  exact ⟨p,e,x,hp.one_lt,Nat.le_of_dvd hm hpm,hp,hpOdd,helt,hepos,heOdd,heS,hpe,hx'⟩

end SmoothOdd
