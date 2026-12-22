module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

@[expose] public section

namespace Hosoya

/-! A direct two-dimensional recurrence proof of the stride identity; no
matrix library is needed. The coefficients act on `(G n, G (n+1))`. -/
structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def coeff : ℕ → Coeff
  | 0 => ⟨1, 0, 0, 1⟩
  | n+1 => let M := coeff n; ⟨M.c, M.d, M.a + M.c, M.b + M.d⟩

def lucas (s : ℕ) : ℤ := (coeff s).a + (coeff s).d

theorem lucas_zero : lucas 0 = 2 := by decide

theorem lucas_one : lucas 1 = 1 := by decide

theorem lucas_succ_succ (s : ℕ) : lucas (s+2) = lucas (s+1) + lucas s := by
  simp only [lucas, coeff]
  ring

theorem coeff_det (s : ℕ) : (coeff s).a * (coeff s).d - (coeff s).b * (coeff s).c = (-1 : ℤ)^s := by
  induction s with
  | zero => norm_num [coeff]
  | succ s ih =>
    rw [pow_succ]
    simp only [coeff]
    calc
      (coeff s).c * ((coeff s).b + (coeff s).d) - (coeff s).d * ((coeff s).a + (coeff s).c) =
          - ((coeff s).a * (coeff s).d - (coeff s).b * (coeff s).c) := by ring
      _ = (-1 : ℤ)^s * (-1) := by rw [ih]; ring

theorem coeff_action (G : ℕ → ℤ) (hG : ∀ i, G (i+2) = G (i+1) + G i)
    (n s : ℕ) :
    G (n+s) = (coeff s).a * G n + (coeff s).b * G (n+1) ∧
    G (n+s+1) = (coeff s).c * G n + (coeff s).d * G (n+1) := by
  induction s with
  | zero => simp [coeff]
  | succ s ih =>
    rcases ih with ⟨ha, hb⟩
    constructor
    · simpa only [coeff, Nat.add_succ] using hb
    · rw [show n + (s+1) + 1 = (n+s)+2 by omega, hG, hb, ha]
      simp only [coeff]
      ring

theorem stride_identity (G : ℕ → ℤ) (hG : ∀ i, G (i+2) = G (i+1) + G i)
    (n s : ℕ) :
    G (n+s+s) = lucas s * G (n+s) - (-1 : ℤ)^s * G n := by
  rcases coeff_action G hG n s with ⟨ha,hb⟩
  have hc := (coeff_action G hG (n+s) s).1
  rw [hc, ha, hb]
  rw [← coeff_det]
  unfold lucas
  ring

end Hosoya
#print axioms Hosoya.stride_identity

namespace Hosoya

private theorem coeff_bd (s : ℕ) : 0 ≤ (coeff s).b ∧ 0 < (coeff s).d := by
  induction s with
  | zero => norm_num [coeff]
  | succ s ih =>
    simp only [coeff]
    constructor <;> omega

private theorem coeff_b_pos {s : ℕ} (hs : 0 < s) : 0 < (coeff s).b := by
  cases s with
  | zero => omega
  | succ s => exact (coeff_bd s).2

private theorem pair_nonzero (G : ℕ → ℤ) (hG : ∀ i, G (i+2) = G (i+1) + G i)
    (hinit : G 0 ≠ 0 ∨ G 1 ≠ 0) (n : ℕ) : G n ≠ 0 ∨ G (n+1) ≠ 0 := by
  induction n with
  | zero => simpa using hinit
  | succ n ih =>
    by_contra hn
    push Not at hn
    obtain ⟨h1,h2⟩ := hn
    have h0 := hG n
    rw [show n+2 = n.succ+1 by omega, h2, h1, zero_add] at h0
    rcases ih with h | h
    · exact h h0.symm
    · exact h h1

/-- Nonzero initial pair implies a positive GCD on any pair a positive stride apart. -/
theorem stride_gcd_pos (G : ℕ → ℤ) (hG : ∀ i, G (i+2) = G (i+1) + G i)
    (hinit : G 0 ≠ 0 ∨ G 1 ≠ 0) (n s : ℕ) (hs : 0 < s) :
    0 < Int.gcd (G n) (G (n+s)) := by
  rw [Int.gcd_pos_iff]
  by_contra hn
  push Not at hn
  obtain ⟨h0,h1⟩ := hn
  have ha := (coeff_action G hG n s).1
  rw [h0,h1,mul_zero,zero_add] at ha
  have hb : (coeff s).b ≠ 0 := ne_of_gt (coeff_b_pos hs)
  have hn1 : G (n+1) = 0 := (mul_eq_zero.mp ha.symm).resolve_left hb
  rcases pair_nonzero G hG hinit n with h|h <;> contradiction

end Hosoya
#print axioms Hosoya.stride_gcd_pos
