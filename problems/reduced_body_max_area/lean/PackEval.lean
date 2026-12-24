module

public import problems.reduced_body_max_area.lean.PackDigits

@[expose] public section

/-! Values of list polynomials and the sums computed by the packed test. -/

namespace ReducedBody.Pack
open Finset

theorem forceN_eq {β : Type} (x : ℕ) (k : ℕ → β) : forceN x k = k x := by cases x <;> rfl

theorem forceI_eq {β : Type} (x : ℤ) (k : ℤ → β) : forceI x k = k x := by
  cases x <;> simp [forceI, forceN_eq]

theorem forceL_eq {α β : Type} (fa : α → (α → β) → β) (h : ∀ x k, fa x k = k x) (l : List α)
    (k : List α → β) : forceL fa l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons c s ih => simp [forceL, h, ih]

theorem forceLN {β : Type} (l : List ℕ) (k : List ℕ → β) : forceL forceN l k = k l :=
  forceL_eq _ forceN_eq _ _

theorem forceT2_eq {β : Type} (l : T2) (k : T2 → β) : forceT2 l k = k l :=
  forceL_eq _ (fun x k => by simp [forceL_eq _ forceI_eq]) _ _

noncomputable def ev1 : P1 → ℝ → ℝ
  | [], _ => 0
  | c :: s, z => c + z * ev1 s z
noncomputable def ev2 : P2 → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: s, b, z => ev1 c z + b * ev2 s b z
noncomputable def ev3 : P3 → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | c :: s, a, b, z => ev2 c b z + a * ev3 s a b z

theorem ev1_sum (s : P1) (z : ℝ) (N : ℕ) (h : s.length ≤ N) :
    ev1 s z = ∑ n ∈ range N, (s.getD n 0 : ℝ) * z ^ n := by
  induction s generalizing N with
  | nil => simp [ev1]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', ev1, ih M (by simpa using h), mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem ev2_sum (s : P2) (b z : ℝ) (N : ℕ) (h : s.length ≤ N) :
    ev2 s b z = ∑ n ∈ range N, ev1 (s.getD n []) z * b ^ n := by
  induction s generalizing N with
  | nil => simp [ev2, ev1]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', ev2, ih M (by simpa using h), mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem ev3_sum (s : P3) (a b z : ℝ) (N : ℕ) (h : s.length ≤ N) :
    ev3 s a b z = ∑ n ∈ range N, ev2 (s.getD n []) b z * a ^ n := by
  induction s generalizing N with
  | nil => simp [ev3, ev2]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', ev3, ih M (by simpa using h), mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem dot_cons (c : ℤ) (s : P1) (x : ℕ) (t : List ℕ) : dot (c :: s) (x :: t) = c * x + dot s t := by
  rcases c with (_ | n) | n
  · show dot s t = ((0 : ℕ) : ℤ) * x + dot s t
    simp
  · rfl
  · rfl

theorem dot_tab (f : ℕ → ℕ) (s : P1) (N i : ℕ) (h : s.length ≤ N) :
    dot s (tab f N i) = ∑ n ∈ range N, s.getD n 0 * (f (i + n) : ℤ) := by
  induction s generalizing N i with
  | nil => simp [dot]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', tab, dot_cons, ih M (i + 1) (by simpa using h), add_comm]
    simp [add_assoc, add_comm 1]

theorem dot2_cons (r : P1) (s : P2) (x : ℕ) (t Zs : List ℕ) :
    dot2 (r :: s) (x :: t) Zs = dot r Zs * x + dot2 s t Zs := by
  cases r <;> simp [dot2, dot]

theorem dot2_tab (f : ℕ → ℕ) (Zs : List ℕ) (s : P2) (N i : ℕ) (h : s.length ≤ N) :
    dot2 s (tab f N i) Zs = ∑ n ∈ range N, dot (s.getD n []) Zs * (f (i + n) : ℤ) := by
  induction s generalizing N i with
  | nil => simp [dot2, dot]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', tab, dot2_cons, ih M (i + 1) (by simpa using h), add_comm]
    simp [add_assoc, add_comm 1]

theorem idot_tab (f : ℕ → ℕ) (wa j : ℕ) (s : List ℤ) (N i : ℕ) (h : s.length ≤ N) :
    idot (tab f N i) wa j s =
      ∑ n ∈ range N, s.getD n 0 * ((f (i + n) / 2 ^ (wa * j) % 2 ^ wa : ℕ) : ℤ) := by
  induction s generalizing N i with
  | nil => simp [idot]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', tab, idot, ih M (i + 1) (by simpa using h), add_comm]
    simp only [show Nat.shiftRight = HShiftRight.hShiftRight from rfl,
      show Nat.mod = HMod.hMod from rfl, Nat.shiftRight_eq_div_pow]
    simp [add_comm]
    exact sum_congr rfl fun x _ => by rw [show x + (i + 1) = i + (x + 1) by omega]

theorem fold_bit (s A n r : ℕ) (h : (fold s A n).testBit r = true) (i : ℕ) (hi : i ≤ n) :
    A.testBit (r + s * i) = true := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            simpa [fold] using h
  | succ n ih =>
    rw [fold, show Nat.land = HAnd.hAnd from rfl, Nat.testBit_and] at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n i with h1 | h1
    · obtain rfl : i = n + 1 := by omega
      have := h.2
      rw [show Nat.shiftRight = HShiftRight.hShiftRight from rfl, Nat.testBit_shiftRight] at this
      rwa [add_comm]
    · exact ih h.1 h1

theorem foldF_bit (f : ℕ → ℕ) (n r : ℕ) (h : (foldF f n).testBit r = true) (i : ℕ) (hi : i ≤ n) :
    (f i).testBit r = true := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            simpa [foldF] using h
  | succ n ih =>
    rw [foldF, show Nat.land = HAnd.hAnd from rfl, Nat.testBit_and] at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n i with h1 | h1
    · obtain rfl : i = n + 1 := by omega
      exact h.2
    · exact ih h.1 h1

theorem rep_bit (s A n r : ℕ) (h : A.testBit r = true) (i : ℕ) (hi : i < n) :
    (rep s A n).testBit (s * i + r) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rep, show Nat.lor = HOr.hOr from rfl, Nat.testBit_or]
    simp only [Bool.or_eq_true]
    rcases Nat.lt_or_ge i n with h1 | h1
    · exact Or.inl (ih h1)
    · obtain rfl : i = n := by omega
      right
      rw [show Nat.shiftLeft = HShiftLeft.hShiftLeft from rfl, Nat.testBit_shiftLeft]
      simp [h]

theorem allN_get (f : ℕ → Bool) (n : ℕ) (h : allN f n = true) (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allN, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i n with h1 | h1
    · exact ih h.2 h1
    · obtain rfl : i = n := by omega
      exact h.1

theorem swap1 {R ι κ : Type*} [CommRing R] (I : Finset ι) (K : Finset κ) (f : κ → R) (A : κ → ι → R)
    (x : ι → R) : ∑ i ∈ I, (∑ k ∈ K, f k * A k i) * x i = ∑ k ∈ K, f k * ∑ i ∈ I, A k i * x i := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem swap2 {R ι κ : Type*} [CommRing R] (I J : Finset ι) (K M : Finset κ) (c : κ → κ → R)
    (A B : κ → ι → R) (x y : ι → R) :
    ∑ i ∈ I, ∑ j ∈ J, (∑ k ∈ K, ∑ m ∈ M, c k m * A k i * B m j) * (x i * y j) =
      ∑ k ∈ K, ∑ m ∈ M, c k m * (∑ i ∈ I, A k i * x i) * ∑ j ∈ J, B m j * y j := by
  have h1 : ∀ i j, (∑ k ∈ K, ∑ m ∈ M, c k m * A k i * B m j) =
      ∑ m ∈ M, (∑ k ∈ K, c k m * A k i) * B m j := by
    intro i j
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [sum_mul]
  have h2 : ∀ i, ∑ j ∈ J, (∑ k ∈ K, ∑ m ∈ M, c k m * A k i * B m j) * (x i * y j) =
      (∑ k ∈ K, (∑ m ∈ M, c k m * ∑ j ∈ J, B m j * y j) * A k i) * x i := by
    intro i
    have : ∀ j, (∑ k ∈ K, ∑ m ∈ M, c k m * A k i * B m j) * (x i * y j) =
        ((∑ m ∈ M, (∑ k ∈ K, c k m * A k i) * B m j) * y j) * x i := by
      intro j; rw [h1]; ring
    simp only [this]
    rw [← sum_mul, swap1]
    congr 1
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [h2]
  rw [swap1]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end ReducedBody.Pack
