module

public import Mathlib

/-!
# Expansions in base `n + 1`

Digit sequences `k : ℕ → ℕ` with `k j ≤ n` and `k j < n` infinitely often correspond to the points
of `[0, 1)`, and the lexicographic order corresponds to the order of the real line.
-/

@[expose] public section

namespace BisymmetricReflexivity

open Set Filter Topology

/-- Digit sequences in base `n + 1` that do not end in `n, n, n, …`. -/
def IsDigits (n : ℕ) (k : ℕ → ℕ) : Prop := (∀ j, k j ≤ n) ∧ ∃ᶠ j in atTop, k j < n

/-- The number with digits `k` in base `n + 1`. -/
noncomputable def value (n : ℕ) (k : ℕ → ℕ) : ℝ := ∑' j, (k j : ℝ) / (n + 1) ^ (j + 1)

lemma hasSum_const {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ (n : ℝ) / (n + 1) ^ (j + 1)) 1 := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (hasSum_geometric_of_lt_one (r := ((n : ℝ) + 1)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith))).mul_left ((n : ℝ) / (n + 1))
  convert h1 using 1
  · ext j
    rw [inv_pow, pow_succ]
    field_simp
  · field_simp
    ring_nf
    field_simp

lemma summable_digits {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ j, k j ≤ n) :
    Summable fun j : ℕ ↦ (k j : ℝ) / (n + 1) ^ (j + 1) :=
  (hasSum_const hn).summable.of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ by
    have : (k j : ℝ) ≤ n := by exact_mod_cast hk j
    gcongr

lemma value_nonneg (n : ℕ) (k : ℕ → ℕ) : 0 ≤ value n k := tsum_nonneg fun j ↦ by positivity

lemma value_lt_one {n : ℕ} {k : ℕ → ℕ} (hk : IsDigits n k) : value n k < 1 := by
  obtain ⟨j, hj⟩ := hk.2.exists
  have hn : 1 ≤ n := by omega
  rw [← (hasSum_const hn).tsum_eq]
  refine Summable.tsum_lt_tsum (i := j) (fun i ↦ ?_) ?_ (summable_digits hn hk.1)
    (hasSum_const hn).summable
  · have : (k i : ℝ) ≤ n := by exact_mod_cast hk.1 i
    gcongr
  · have : (k j : ℝ) < n := by exact_mod_cast hj
    gcongr

lemma value_pos {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ j, k j ≤ n) {i : ℕ} (hi : k i ≠ 0) :
    0 < value n k := by
  refine (summable_digits hn hk).tsum_pos (fun j ↦ by positivity) i ?_
  have : (0 : ℝ) < k i := by exact_mod_cast Nat.pos_of_ne_zero hi
  positivity

lemma value_split {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ j, k j ≤ n) (i : ℕ) :
    value n k = ∑ j ∈ Finset.range i, (k j : ℝ) / (n + 1) ^ (j + 1) +
      value n (fun j ↦ k (j + i)) / (n + 1) ^ i := by
  rw [value, ← (summable_digits hn hk).sum_add_tsum_nat_add i, value, ← tsum_div_const]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [div_div, ← pow_add]
  congr 2
  ring

lemma IsDigits.shift {n : ℕ} {k : ℕ → ℕ} (hk : IsDigits n k) (i : ℕ) :
    IsDigits n fun j ↦ k (j + i) := by
  refine ⟨fun j ↦ hk.1 _, frequently_atTop.2 fun a ↦ ?_⟩
  obtain ⟨b, hb, hb'⟩ := frequently_atTop.1 hk.2 (a + i)
  exact ⟨b - i, by omega, by simpa [Nat.sub_add_cancel (show i ≤ b by omega)] using hb'⟩

lemma value_lt_value {n : ℕ} {k l : ℕ → ℕ} (hk : IsDigits n k) (hl : ∀ j, l j ≤ n) {i : ℕ}
    (hi : ∀ j < i, k j = l j) (hkl : k i < l i) : value n k < value n l := by
  have hn : 1 ≤ n := by have := hl i; omega
  rw [value_split hn hk.1 (i + 1), value_split hn hl (i + 1), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_congr rfl fun j hj ↦ by rw [hi j (Finset.mem_range.1 hj)]]
  have h1 := value_lt_one (hk.shift (i + 1))
  have h2 := value_nonneg n fun j ↦ l (j + (i + 1))
  have h3 : (k i : ℝ) + 1 ≤ l i := by exact_mod_cast hkl
  rw [add_assoc, add_assoc, ← add_div, ← add_div]
  have h4 : (k i : ℝ) + value n (fun j ↦ k (j + (i + 1))) <
      l i + value n (fun j ↦ l (j + (i + 1))) := by linarith
  gcongr

lemma exists_first_ne {k l : ℕ → ℕ} (h : k ≠ l) : ∃ i, (∀ j < i, k j = l j) ∧ k i ≠ l i := by
  classical
  have hex := Function.ne_iff.1 h
  exact ⟨Nat.find hex, fun j hj ↦ not_not.1 (Nat.find_min hex hj), Nat.find_spec hex⟩

lemma value_injective {n : ℕ} {k l : ℕ → ℕ} (hk : IsDigits n k) (hl : IsDigits n l)
    (h : value n k = value n l) : k = l := by
  by_contra hne
  obtain ⟨i, hi, hi'⟩ := exists_first_ne hne
  rcases hi'.lt_or_gt with h1 | h1
  · exact (value_lt_value hk hl.1 hi h1).ne h
  · exact (value_lt_value hl hk.1 (fun j hj ↦ (hi j hj).symm) h1).ne' h

/-- The remainders of the expansion of `x`. -/
noncomputable def rem (n : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j + 1 => Int.fract ((n + 1) * rem n x j)

/-- The digits of `x` in base `n + 1`. -/
noncomputable def digit (n : ℕ) (x : ℝ) (j : ℕ) : ℕ := ⌊(n + 1) * rem n x j⌋₊

lemma rem_mem {x : ℝ} (hx : x ∈ Ico 0 1) (n j : ℕ) : rem n x j ∈ Ico (0 : ℝ) 1 := by
  cases j with
  | zero => exact hx
  | succ j => exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma digit_le {x : ℝ} (hx : x ∈ Ico 0 1) (n j : ℕ) : digit n x j ≤ n := by
  have h := rem_mem hx n j
  refine Nat.lt_succ_iff.1 ((Nat.floor_lt (by have := h.1; positivity)).2 ?_)
  push_cast
  nlinarith [h.2]

lemma sum_digit {x : ℝ} (hx : x ∈ Ico 0 1) (n i : ℕ) :
    ∑ j ∈ Finset.range i, (digit n x j : ℝ) / (n + 1) ^ (j + 1) + rem n x i / (n + 1) ^ i = x := by
  induction i with
  | zero => simp [rem]
  | succ i ih =>
    have h : (digit n x i : ℝ) + rem n x (i + 1) = (n + 1) * rem n x i := by
      have h0 : (0 : ℝ) ≤ (n + 1) * rem n x i := by have := (rem_mem hx n i).1; positivity
      rw [digit, rem, natCast_floor_eq_intCast_floor h0, Int.floor_add_fract]
    have h1 : ((n : ℝ) + 1) * rem n x i / (n + 1) ^ (i + 1) = rem n x i / (n + 1) ^ i := by
      rw [pow_succ', mul_div_mul_left _ _ (by positivity)]
    rw [Finset.sum_range_succ, add_assoc, ← add_div, h, h1, ih]

lemma value_digit {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ico 0 1) : value n (digit n x) = x := by
  have h1 := (summable_digits hn (digit_le hx n)).hasSum.tendsto_sum_nat
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Tendsto (fun i ↦ rem n x i / ((n : ℝ) + 1) ^ i) atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((n : ℝ) + 1)⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith)))
    · have := (rem_mem hx n i).1; positivity
    · rw [inv_pow, ← one_div]
      have := (rem_mem hx n i).2.le
      gcongr
  have h3 := h1.add h2
  simp only [sum_digit hx, add_zero] at h3
  exact (tendsto_nhds_unique h3 tendsto_const_nhds)

lemma isDigits_digit {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ico 0 1) :
    IsDigits n (digit n x) := by
  refine ⟨digit_le hx n, fun hcon ↦ ?_⟩
  obtain ⟨i, hi⟩ := eventually_atTop.1 hcon
  have h1 := value_split hn (digit_le hx n) i
  have h2 : value n (fun j ↦ digit n x (j + i)) = 1 := by
    rw [← (hasSum_const hn).tsum_eq, value]
    refine tsum_congr fun j ↦ ?_
    rw [show digit n x (j + i) = n from
      le_antisymm (digit_le hx n _) (not_lt.1 (hi (j + i) (by omega)))]
  rw [value_digit hn hx, h2] at h1
  nth_rewrite 1 [← sum_digit hx n i] at h1
  have h3 := add_left_cancel h1
  rw [div_left_inj₀ (by positivity)] at h3
  exact (rem_mem hx n i).2.ne h3

lemma digit_value {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : IsDigits n k) :
    digit n (value n k) = k :=
  have hx : value n k ∈ Ico (0 : ℝ) 1 := ⟨value_nonneg n k, value_lt_one hk⟩
  value_injective (isDigits_digit hn hx) hk (value_digit hn hx)

/-- The order of the line is the lexicographic order of the digits. -/
lemma exists_digit_lt {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1)
    (hxy : x < y) : ∃ i, (∀ j < i, digit n x j = digit n y j) ∧ digit n x i < digit n y i := by
  have hne : digit n x ≠ digit n y := fun h ↦ hxy.ne (by
    rw [← value_digit hn hx, ← value_digit hn hy, h])
  obtain ⟨i, hi, hi'⟩ := exists_first_ne hne
  refine ⟨i, hi, hi'.lt_of_le (not_lt.1 fun h ↦ hxy.not_gt ?_)⟩
  rw [← value_digit hn hx, ← value_digit hn hy]
  exact value_lt_value (isDigits_digit hn hy) (digit_le hx n) (fun j hj ↦ (hi j hj).symm) h

lemma IsDigits.add {n m : ℕ} {k l : ℕ → ℕ} (hk : IsDigits n k) (hl : IsDigits m l) :
    IsDigits (n + m) (k + l) :=
  ⟨fun j ↦ add_le_add (hk.1 j) (hl.1 j), hk.2.mono fun j hj ↦ add_lt_add_of_lt_of_le hj (hl.1 j)⟩

end BisymmetricReflexivity
