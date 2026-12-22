module

public import problems.mary_partition_residues.lean.GeneralRepCount
public import problems.mary_partition_residues.lean.EvenAryCore
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Mary
open Finset

def block (m : ℕ) (hm : 2 ≤ m) (t : ℕ) : ℕ := b m hm (m*t)

theorem const_blocks (m : ℕ) (hm : 2 ≤ m) (t r : ℕ) (hr : r < m) :
    b m hm (m*t+r) = block m hm t := by
  unfold block
  rw [b_sum m hm (m*t+r), b_sum m hm (m*t)]
  have hp : 0 < m := by omega
  rw [Nat.mul_add_div hp,Nat.div_eq_of_lt hr,add_zero,Nat.mul_comm m t,Nat.mul_div_cancel _ hp]

theorem block_zero (m : ℕ) (hm : 2 ≤ m) : block m hm 0 = 1 := by
  simp [block,b_zero]

theorem block_eq_div (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    b m hm n = block m hm (n/m) := by
  have heq : m*(n/m)+n%m=n := by
    have := Nat.mod_add_div n m
    omega
  calc
    b m hm n = b m hm (m*(n/m)+n%m) := congrArg (b m hm) heq.symm
    _ = block m hm (n/m) := const_blocks m hm (n/m) (n%m) (Nat.mod_lt n (by omega))

theorem block_succ (m : ℕ) (hm : 2 ≤ m) (t : ℕ) :
    block m hm (t+1) = block m hm t + block m hm ((t+1)/m) := by
  have hp : 0 < m := by omega
  unfold block
  rw [b_sum m hm (m*(t+1)), b_sum m hm (m*t)]
  rw [Nat.mul_comm m (t+1),Nat.mul_div_cancel _ hp,
      Nat.mul_comm m t,Nat.mul_div_cancel _ hp,Finset.sum_range_succ]
  rw [block_eq_div m hm (t+1)]
  rfl

theorem block_digit (m : ℕ) (hm : 2 ≤ m) (t j : ℕ) (hj : 1≤j ∧ j≤m) :
    block m hm (m*t+(j-1)) =
      j*block m hm t + m*EvenAry.Prefix (block m hm) t := by
  rw [EvenAry.digit hm (block_succ m hm) t (j-1) (by omega),show j-1+1=j by omega,add_comm]

theorem two_tri (n : ℕ) : 2*EvenAry.tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [EvenAry.tri,mul_add,ih]
    ring

theorem odd_dvd_tri {d m : ℕ} (hd : Odd d) (hdm : d ∣ m) : d ∣ EvenAry.tri m := by
  have hc : d.Coprime 2 := Nat.coprime_two_right.mpr hd
  apply hc.dvd_of_dvd_mul_left
  rw [two_tri]
  exact dvd_mul_of_dvd_left hdm (m+1)

theorem prefix_odd_block (m : ℕ) (hm : 2 ≤ m) (d : ℕ)
    (hd : Odd d) (hdm : d ∣ m) (t : ℕ) :
    EvenAry.Prefix (block m hm) (m*t) ≡ 0 [MOD d] := by
  induction t with
  | zero => simp [EvenAry.Prefix,Nat.ModEq]
  | succ t ih =>
    rw [EvenAry.prefix_block hm (block_succ m hm)]
    have h1 : m*m*EvenAry.Prefix (block m hm) t ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdm m) _)
    have h2 : EvenAry.tri m * block m hm t ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (odd_dvd_tri hd hdm) _)
    simpa using (ih.add h1).add h2

theorem prefix_odd_digit (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : Odd d) (hdm : d ∣ m)
    (t j : ℕ) (hj : 1≤j ∧ j≤m) :
    EvenAry.Prefix (block m hm) (m*t+(j-1)) ≡
      EvenAry.tri (j-1)*block m hm t [MOD d] := by
  rw [EvenAry.prefix_digit hm (block_succ m hm) t (j-1) (by omega)]
  have h1 : (j-1)*m*EvenAry.Prefix (block m hm) t ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdm _) _)
  simpa using ((prefix_odd_block m hm d hd hdm t).add h1).add
    (Nat.ModEq.refl (EvenAry.tri (j-1)*block m hm t))

end Mary
