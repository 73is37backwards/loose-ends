module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic

@[expose] public section
namespace Happy

def D (b n : ℕ) : ℕ := ((Nat.digits b n).map fun d => d^2).sum
def S (b c n : ℕ) : ℕ := c + D b n

@[simp] theorem D_zero (b : ℕ) : D b 0 = 0 := by simp [D]
theorem D_digit {b n : ℕ} (hn : n < b) : D b n = n^2 := by
  by_cases h : n = 0
  · simp [h]
  · simp [D, Nat.digits_of_lt b n h hn]

theorem D_append {b n m r : ℕ} (hb : 1 < b) (hn : n < b^r) :
    D b (n + b^r*m) = D b n + D b m := by
  by_cases hm : m = 0
  · simp [hm]
  have hl := (Nat.digits_length_le_iff hb n).2 hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
  have hh := Nat.digits_append_zeroes_append_digits (b:=b) (k:=k) (m:=m) (n:=n) hb (by omega)
  rw [← hk] at hh
  simp [D, ← hh, List.map_append, List.sum_append, List.map_replicate]

theorem D_shift {b n r : ℕ} (hb : 1 < b) : D b (b^r*n) = D b n := by
  simpa using (D_append (b:=b) (n:=0) (m:=n) (r:=r) hb (by positivity))

theorem D_pow_sub_one {b r : ℕ} (hb : 1 < b) :
    D b (b^r-1) = r*(b-1)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : 0 < b^r := by positivity
    have he : b^(r+1)-1 = (b-1)+b*(b^r-1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib]
      have hpb : b ≤ b*b^r := by nlinarith
      omega
    rw [he]
    have h := D_append (b:=b) (n:=b-1) (m:=b^r-1) (r:=1) hb (by simpa using Nat.sub_lt (by omega : 0 < b) (by decide : 0 < 1))
    rw [pow_one] at h
    rw [h, D_digit (by omega : b-1<b), ih]
    ring

theorem D_parity {b n : ℕ} (hb : b % 2 = 1) : D b n % 2 = n % 2 := by
  have h := Nat.modEq_digits_sum 2 b hb n
  unfold Nat.ModEq at h
  rw [h]
  unfold D
  induction Nat.digits b n with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, Nat.add_mod]
    have ha : a^2%2 = a%2 := by
      rw [pow_two, Nat.mul_mod]
      have h := Nat.mod_lt a (by decide : 0 < 2)
      interval_cases a % 2 <;> decide
    rw [ha]
    omega

end Happy
