module

public import problems.reduced_body_max_area.lean.Pack
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic

@[expose] public section

/-! Digits of packed numbers. -/

namespace ReducedBody.Pack
open Finset Polynomial

theorem sum_lt (B : ℕ) (c : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, c i < B) :
    ∑ i ∈ range n, c i * B ^ i < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 : c n + 1 ≤ B := h n (by omega)
    nlinarith [Nat.mul_le_mul_right (B ^ n) h2]

theorem digit (B : ℕ) (c : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, c i < B) (i : ℕ) (hi : i < n) :
    (∑ j ∈ range n, c j * B ^ j) / B ^ i % B = c i := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h i hi)
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - i - 1, by omega⟩
  rw [sum_range_add, sum_range_succ']
  have h1 := sum_lt B c i fun j hj => h j (by omega)
  have e : ∑ k ∈ range m, c (i + (k + 1)) * B ^ (i + (k + 1)) =
      B ^ i * (B * ∑ k ∈ range m, c (i + (k + 1)) * B ^ k) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [e, show i + 0 = i from rfl, show ∑ j ∈ range i, c j * B ^ j +
      (B ^ i * (B * ∑ k ∈ range m, c (i + (k + 1)) * B ^ k) + c i * B ^ i) =
      ∑ j ∈ range i, c j * B ^ j + B ^ i * (c i + B * ∑ k ∈ range m, c (i + (k + 1)) * B ^ k)
      by ring, Nat.add_mul_div_left _ _ (pow_pos hB i), Nat.div_eq_of_lt h1, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h i hi)]

/-- The top bit of a digit. -/
theorem testBit_digit (w : ℕ) (hw : 0 < w) (c : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, c i < 2 ^ w)
    (i : ℕ) (hi : i < n) :
    (∑ j ∈ range n, c j * (2 ^ w) ^ j).testBit (w * i + (w - 1)) = decide (2 ^ (w - 1) ≤ c i) := by
  have e := digit _ c n h i hi
  rw [← pow_mul] at e
  have e2 : (∑ j ∈ range n, c j * (2 ^ w) ^ j).testBit (w * i + (w - 1)) = (c i).testBit (w - 1) := by
    rw [← e, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
    simp [hw]
  rw [e2, Nat.testBit_eq_decide_div_mod_eq]
  have h1 := h i hi
  have h2 : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  rw [h2] at h1
  have h3 : c i / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul h1
  rw [Nat.mod_eq_of_lt h3]
  congr 1
  rw [← Nat.one_le_div_iff (by positivity)]
  exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) :
    ∑ r ∈ range (m * n), f r = ∑ i ∈ range m, ∑ j ∈ range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The coefficients of `mono`. -/
noncomputable def bp (D v d k : ℕ) : ℕ[X] := (C v + C (v + 1) * X) ^ k * (C D * (1 + X)) ^ (d - k)

noncomputable def bc (D v d k i : ℕ) : ℕ := (bp D v d k).coeff i

theorem bp_deg (D v d k : ℕ) (hk : k ≤ d) : (bp D v d k).natDegree < d + 1 := by
  have h1 : (C v + C (v + 1) * X : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have h2 : (C D * (1 + X) : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have h3 := natDegree_mul_le (p := (C v + C (v + 1) * X : ℕ[X]) ^ k)
    (q := (C D * (1 + X)) ^ (d - k))
  have h4 := natDegree_pow_le_of_le k h1
  have h5 := natDegree_pow_le_of_le (d - k) h2
  unfold bp
  omega

theorem bc_zero (D v d k i : ℕ) (hk : k ≤ d) (hi : d < i) : bc D v d k i = 0 :=
  coeff_eq_zero_of_natDegree_lt (by have := bp_deg D v d k hk; omega)

theorem mono_eq (D v d k Y : ℕ) (hk : k ≤ d) :
    mono D v d k Y = ∑ i ∈ range (d + 1), bc D v d k i * Y ^ i := by
  have h := eval_eq_sum_range' (bp_deg D v d k hk) Y
  unfold bc
  rw [← h, bp, mono]
  simp

theorem bc_le (D v d k i : ℕ) (hk : k ≤ d) (hi : i ≤ d) : bc D v d k i ≤ mono D v d k 1 := by
  rw [mono_eq _ _ _ _ _ hk]
  simp only [one_pow, mul_one]
  exact single_le_sum (f := fun i => bc D v d k i) (fun _ _ => Nat.zero_le _) (by simp; omega)

theorem mono_real (D v d k : ℕ) (hk : k ≤ d) (x y : ℝ) :
    ((v : ℝ) * x + (v + 1) * y) ^ k * (D * (x + y)) ^ (d - k) =
      ∑ i ∈ range (d + 1), (bc D v d k i : ℝ) * (x ^ (d - i) * y ^ i) := by
  have key : ∀ x : ℝ, x ≠ 0 → ((v : ℝ) * x + (v + 1) * y) ^ k * (D * (x + y)) ^ (d - k) =
      ∑ i ∈ range (d + 1), (bc D v d k i : ℝ) * (x ^ (d - i) * y ^ i) := by
    intro x hx
    have h := eval₂_eq_sum_range' (Nat.castRingHom ℝ) (bp_deg D v d k hk) (y / x)
    have h2 : eval₂ (Nat.castRingHom ℝ) (y / x) (bp D v d k) =
        ((v : ℝ) + (v + 1) * (y / x)) ^ k * (D * (1 + y / x)) ^ (d - k) := by
      simp [bp, eval₂_mul, eval₂_pow, eval₂_add]
    rw [h2] at h
    have e1 : ((v : ℝ) * x + (v + 1) * y) = x * ((v : ℝ) + (v + 1) * (y / x)) := by field_simp
    have e2 : (D * (x + y) : ℝ) = x * (D * (1 + y / x)) := by field_simp
    rw [e1, e2, mul_pow, mul_pow, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by
      intro a b c d; ring, h, ← pow_add, show k + (d - k) = d by omega, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have : i ≤ d := by simp at hi; omega
    rw [show x ^ d = x ^ (d - i) * x ^ i by rw [← pow_add]; congr 1; omega, div_pow]
    have : x ^ i ≠ 0 := pow_ne_zero _ hx
    simp only [bc, eq_natCast]
    field_simp
  have hc1 : Continuous fun x : ℝ => ((v : ℝ) * x + (v + 1) * y) ^ k * (D * (x + y)) ^ (d - k) := by
    fun_prop
  have hc2 : Continuous fun x : ℝ =>
      ∑ i ∈ range (d + 1), (bc D v d k i : ℝ) * (x ^ (d - i) * y ^ i) := by fun_prop
  exact congrFun (hc1.ext_on (dense_compl_singleton (0 : ℝ)) hc2 fun x hx => key x hx) x

/-- Digits of a strip of cells. -/
noncomputable def bs (D v d k e s : ℕ) : ℕ := bc D (v + s / e) d k (s % e)

theorem strip_eq (D v d k Y e n : ℕ) (hk : k ≤ d) (he : d + 1 ≤ e) :
    strip D v d k Y (Y ^ e) n = ∑ s ∈ range (n * e), bs D v d k e s * Y ^ s := by
  induction n with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip, ih, Nat.succ_mul, sum_range_add, mono_eq _ _ _ _ _ hk, sum_mul]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [sum_range_add _ (d + 1) m, sum_eq_zero (s := range m), add_zero]
    · refine sum_congr rfl fun i hi => ?_
      have hi : i < d + 1 := by simpa using hi
      unfold bs
      rw [Nat.mul_comm n, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), ← pow_mul]
      ring
    · intro i hi
      have hi : i < m := by simpa using hi
      unfold bs
      rw [Nat.mul_comm n, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), bc_zero _ _ _ _ _ hk (by omega), zero_mul]

end ReducedBody.Pack
