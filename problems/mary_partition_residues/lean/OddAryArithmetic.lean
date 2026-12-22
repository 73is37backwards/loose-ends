module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

@[expose] public section
namespace OddAryArithmetic

theorem affine_witness (d a c r : ℕ) (hd : 0 < d) (hc : a.Coprime d) :
    ∃ k : ℕ, a*k+c ≡ r [MOD d] := by
  let : NeZero d := ⟨by omega⟩
  let w : (ZMod d)ˣ := ZMod.unitOfCoprime a hc
  let z : ZMod d := ↑w⁻¹ * ((r : ZMod d) - c)
  refine ⟨z.val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff (a*z.val+c) r d).mp
  push_cast
  rw [← ZMod.coe_unitOfCoprime a hc, ZMod.natCast_zmod_val]
  change (↑w : ZMod d) * (↑w⁻¹ * ((r : ZMod d) - c)) + c = r
  rw [← mul_assoc, Units.mul_inv, one_mul]
  ring

theorem lambda_coprime (m q e : ℕ) (hq : q ∣ m) :
    (1 + m*((e-1)/2)).Coprime (m*q) := by
  have hm : (1 + m*((e-1)/2)).Coprime m := by
    rw [mul_comm m ((e-1)/2), Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left m
  exact hm.mul_right (Nat.Coprime.coprime_dvd_right hq hm)

theorem nonunit_witness (m d r : ℕ) (hmpos : 0 < m) (hd : 0 < d) (hdm : d ∣ m)
    (hodd : Odd d) (hn : ¬r.Coprime d) :
    ∃ e q x : ℕ, 1 < e ∧ e ≤ m ∧ Odd e ∧ q < d ∧ 0 < q ∧
      Odd q ∧ q ∣ m ∧ e*q = d ∧ e*(1+m*((e-1)/2))*x ≡ r [MOD m*d] := by
  let e := r.gcd d
  let q := d/e
  have hed : e ∣ d := Nat.gcd_dvd_right r d
  have her : e ∣ r := Nat.gcd_dvd_left r d
  have hem : e ∣ m := dvd_trans hed hdm
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos hed hd
  have hegt : 1 < e := by
    by_contra hh
    apply hn
    change e = 1
    omega
  have heq : e*q=d := by rw [mul_comm, Nat.div_mul_cancel hed]
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hed) hepos
  have hqlt : q < d := Nat.div_lt_self hd hegt
  have hqd : q ∣ d := ⟨e,by rw [mul_comm,heq]⟩
  have hqm : q ∣ m := dvd_trans hqd hdm
  have heodd : Odd e := by
    apply Nat.coprime_two_right.mp
    exact Nat.Coprime.coprime_dvd_left hed (Nat.coprime_two_right.mpr hodd)
  have hqodd : Odd q := by
    apply Nat.coprime_two_right.mp
    exact Nat.Coprime.coprime_dvd_left hqd (Nat.coprime_two_right.mpr hodd)
  have hmpos' : 0<m*q := Nat.mul_pos hmpos hqpos
  obtain ⟨x,hx⟩ := affine_witness (m*q) (1+m*((e-1)/2)) 0 (r/e) hmpos' (lambda_coprime m q e hqm)
  rw [add_zero] at hx
  have hx' := hx.mul_left' e
  rw [show e*(m*q)=m*d by rw [← heq]; ring, show e*(r/e)=r by rw [mul_comm,Nat.div_mul_cancel her], ← mul_assoc] at hx'
  refine ⟨e,q,x,hegt,Nat.le_of_dvd hmpos hem,heodd,hqlt,hqpos,hqodd,hqm,heq,hx'⟩

end OddAryArithmetic
