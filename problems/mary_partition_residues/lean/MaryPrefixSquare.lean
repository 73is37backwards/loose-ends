module

public import problems.mary_partition_residues.lean.MaryBlock

@[expose] public section

namespace EvenAry
open Finset

variable {m : ℕ} {B : ℕ → ℕ}
variable (hm : 2 ≤ m)
variable (hstep : ∀ t, B (t+1) = B t + B ((t+1)/m))

include hm hstep

theorem prefix_exact_block (t : ℕ) :
    Prefix B (m*t) = m*m*Prefix (Prefix B) t + tri m*Prefix B t := by
  induction t with
  | zero => simp [Prefix]
  | succ t ih =>
    rw [prefix_block hm hstep,ih,prefix_succ,prefix_succ]
    ring

theorem prefix_exact_digit (t j : ℕ) (hj : 1 ≤ j ∧ j ≤ m) :
    Prefix B (m*t+(j-1)) =
      m*m*Prefix (Prefix B) t +
      (tri m + m*(j-1))*Prefix B t +
      tri (j-1)*B t := by
  rw [prefix_digit hm hstep t (j-1) (by omega),prefix_exact_block hm hstep]
  ring

theorem prefix_square_digit (d : ℕ) (hdm : d ∣ m*m)
    (t j : ℕ) (hj : 1 ≤ j ∧ j ≤ m) :
    Prefix B (m*t+(j-1)) ≡
      (tri m+m*(j-1))*Prefix B t + tri (j-1)*B t [MOD d] := by
  rw [prefix_exact_digit hm hstep t j hj]
  have hzero : m*m*Prefix (Prefix B) t ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdm _)
  simpa using (hzero.add (Nat.ModEq.refl ((tri m+m*(j-1))*Prefix B t))).add
      (Nat.ModEq.refl (tri (j-1)*B t))

omit hm hstep

theorem tri_square_dvd {d m : ℕ} (hd : Odd d) (hdm : d ∣ m*m) :
    d ∣ tri m * tri m := by
  have hc : d.Coprime 2 := Nat.coprime_two_right.mpr hd
  apply hc.dvd_of_dvd_mul_left
  apply hc.dvd_of_dvd_mul_left
  rw [show 2*(2*(tri m*tri m)) = (2*tri m)*(2*tri m) by ring, Mary.two_tri]
  rw [show (m*(m+1))*(m*(m+1)) = (m*m)*((m+1)*(m+1)) by ring]
  exact dvd_mul_of_dvd_left hdm _

theorem tri_eq_half (m : ℕ) : tri m = m*(m+1)/2 := by
  rw [← Mary.two_tri,mul_comm,Nat.mul_div_cancel _ (by decide : 0 < 2)]

end EvenAry

namespace Mary
open EvenAry

theorem prefix_exact_digit (m : ℕ) (hm : 2 ≤ m) (t j : ℕ) (hj : 1 ≤ j ∧ j ≤ m) :
    Prefix (block m hm) (m*t+(j-1)) =
      m*m*Prefix (Prefix (block m hm)) t +
      (tri m+m*(j-1))*Prefix (block m hm) t + tri (j-1)*block m hm t :=
  EvenAry.prefix_exact_digit hm (block_succ m hm) t j hj

theorem prefix_square_digit (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hdm : d ∣ m*m)
    (t j : ℕ) (hj : 1 ≤ j ∧ j ≤ m) :
    Prefix (block m hm) (m*t+(j-1)) ≡
      (tri m+m*(j-1))*Prefix (block m hm) t + tri (j-1)*block m hm t [MOD d] :=
  EvenAry.prefix_square_digit hm (block_succ m hm) d hdm t j hj

end Mary
