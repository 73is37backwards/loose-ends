module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace NathansonRMinimal
theorem signed_radix_zero (R : ℕ) (hR : 0 < R) {n : ℕ} (c : Fin n → ℤ)
    (hc : ∀ i, (c i).natAbs < R)
    (hs : ∑ i, c i * (R:ℤ)^i.val = 0) : ∀ i, c i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let t : ℤ := ∑ i : Fin n, c i.succ * (R:ℤ)^i.val
    have Htail : (∑ i : Fin n, c i.succ * (R:ℤ)^i.succ.val) = (R:ℤ)*t := by
      unfold t
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ, pow_succ]
      ring
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, mul_one] at hs
    rw [Htail] at hs
    have hdiv : (R:ℤ) ∣ c 0 := ⟨-t, by linarith⟩
    have h0 : c 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using hc 0)
    have hRt : (R:ℤ) * t = 0 := by linarith
    have ht : t = 0 := (mul_eq_zero.mp hRt).resolve_left (by exact_mod_cast hR.ne')
    intro i
    refine Fin.cases h0 (fun j => ?_) i
    exact ih (fun j => c j.succ) (fun j => hc j.succ) ht j
theorem small_constant_separation (L : ℕ) (a d : ℤ) (hd : d.natAbs ≤ L)
    (he : a * ((L+1:ℕ):ℤ) + d = 0) : a = 0 ∧ d = 0 := by
  have hdiv : ((L+1:ℕ):ℤ) ∣ d := ⟨-a, by linarith⟩
  have hd0 : d = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simp; omega)
  rw [hd0, add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_right (by positivity), hd0⟩
def tag (B L : ℕ) (i : ℕ) : ℤ := ((L+1:ℕ):ℤ) * ((B+1:ℕ):ℤ)^i
theorem tag_pos (B L i : ℕ) : 0 < tag B L i := by
  unfold tag
  positivity
theorem tag_ge (B L i : ℕ) : ((L+1:ℕ):ℤ) ≤ tag B L i := by
  unfold tag
  have h : (1:ℤ) ≤ ((B+1:ℕ):ℤ)^i := one_le_pow₀ (by exact_mod_cast (show 1≤B+1 by omega))
  simpa using mul_le_mul_of_nonneg_left h (show 0≤((L+1:ℕ):ℤ) by positivity)
theorem tag_separation {n : ℕ} (B L : ℕ) (c : Fin n → ℤ) (d : ℤ)
    (hc : ∀ i, (c i).natAbs ≤ B) (hd : d.natAbs ≤ L)
    (he : (∑ i, c i * tag B L i.val) + d = 0) :
    (∀ i, c i = 0) ∧ d = 0 := by
  have hsum : (∑ i, c i * tag B L i.val) =
      (∑ i, c i * ((B+1:ℕ):ℤ)^i.val) * ((L+1:ℕ):ℤ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold tag
    ring
  rw [hsum] at he
  obtain ⟨hs,hd0⟩ := small_constant_separation L _ d hd he
  exact ⟨signed_radix_zero (B+1) (by omega) c (fun i => by have hi := hc i; omega) hs, hd0⟩
end NathansonRMinimal

