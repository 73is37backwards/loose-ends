module

public import Mathlib
public import problems.kiss_bisymmetric_reflexivity.lean.Compact
public import problems.kiss_bisymmetric_reflexivity.lean.Digits

/-!
# An associative operation with one reflexive point and dense discontinuities

The real line is coded, in an order preserving way, by a subsemigroup of a lexicographic product.
-/

@[expose] public section

namespace BisymmetricReflexivity

open Set Filter Topology

/-- The lexicographic monoid that contains the codes. -/
abbrev Code : Type := ℤ ×ₗ (ℕ ×ₗ Lex (ℕ → ℕ))

/-- The element with integer part `N`, level `n` and digits `k`. -/
def mk (N : ℤ) (n : ℕ) (k : ℕ → ℕ) : Code := toLex (N, toLex (n, toLex k))

lemma mk_add (N M : ℤ) (n m : ℕ) (k l : ℕ → ℕ) :
    mk N n k + mk M m l = mk (N + M) (n + m) (k + l) := rfl

lemma mk_inj {N M : ℤ} {n m : ℕ} {k l : ℕ → ℕ} (h : mk N n k = mk M m l) :
    N = M ∧ n = m ∧ k = l := by
  have h1 := congrArg (fun z : Code ↦ (ofLex z).1) h
  have h2 := congrArg (fun z : Code ↦ (ofLex (ofLex z).2).1) h
  have h3 := congrArg (fun z : Code ↦ ofLex (ofLex (ofLex z).2).2) h
  exact ⟨h1, h2, h3⟩

lemma mk_lt_mk {N M : ℤ} {n m : ℕ} {k l : ℕ → ℕ} : mk N n k < mk M m l ↔
    N < M ∨ N = M ∧ (n < m ∨ n = m ∧ ∃ i, (∀ j < i, k j = l j) ∧ k i < l i) := by
  rw [mk, mk, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  rfl

/-- The codes of real numbers. -/
def IsCode (z : Code) : Prop := (∃ N, z = mk N 0 0) ∨
  ∃ N n k, z = mk N n k ∧ 1 ≤ n ∧ IsDigits n k ∧ (2 ≤ n ∨ ∃ i, k i ≠ 0)

lemma IsCode.add {z w : Code} (hz : IsCode z) (hw : IsCode w) : IsCode (z + w) := by
  obtain ⟨N, rfl⟩ | ⟨N, n, k, rfl, hn, hk, hk'⟩ := hz <;>
  obtain ⟨M, rfl⟩ | ⟨M, m, l, rfl, hm, hl, hl'⟩ := hw
  · exact .inl ⟨N + M, rfl⟩
  · exact .inr ⟨N + M, m, l, by rw [mk_add, zero_add, zero_add], hm, hl, hl'⟩
  · exact .inr ⟨N + M, n, k, by rw [mk_add, add_zero, add_zero], hn, hk, hk'⟩
  · exact .inr ⟨N + M, n + m, k + l, mk_add .., by omega, hk.add hl, .inl (by omega)⟩

/-- The point `1 / (1 - t)` of `[1, ∞)`, where `t` is the fractional part of `x`. -/
noncomputable def lift (x : ℝ) : ℝ := (1 - Int.fract x)⁻¹

lemma one_le_lift (x : ℝ) : 1 ≤ lift x :=
  (one_le_inv₀ (sub_pos.2 (Int.fract_lt_one x))).2 (by linarith [Int.fract_nonneg x])

lemma one_le_floor_lift (x : ℝ) : 1 ≤ ⌊lift x⌋₊ := Nat.one_le_floor_iff _ |>.2 (one_le_lift x)

lemma sub_floor_mem {u : ℝ} (hu : 0 ≤ u) : u - ⌊u⌋₊ ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Nat.floor_le hu), by linarith [Nat.lt_floor_add_one u]⟩

open Classical in
/-- The code of a real number. -/
noncomputable def code (x : ℝ) : Code :=
  if Int.fract x = 0 then mk ⌊x⌋ 0 0
  else mk ⌊x⌋ ⌊lift x⌋₊ (digit ⌊lift x⌋₊ (lift x - ⌊lift x⌋₊))

lemma isCode_code (x : ℝ) : IsCode (code x) := by
  rw [code]
  split_ifs with h
  · exact .inl ⟨_, rfl⟩
  · have h1 := one_le_floor_lift x
    have h2 := sub_floor_mem (zero_le_one.trans (one_le_lift x))
    refine .inr ⟨_, _, _, rfl, h1, isDigits_digit h1 h2, ?_⟩
    by_contra! hcon
    have h3 : ⌊lift x⌋₊ = 1 := by omega
    have h4 := value_digit h1 h2
    have h5 : value ⌊lift x⌋₊ (digit ⌊lift x⌋₊ (lift x - ⌊lift x⌋₊)) = 0 := by
      simp [value, hcon.2]
    rw [h5, h3] at h4
    have h6 : lift x = 1 := by push_cast at h4; linarith
    rw [lift, inv_eq_one] at h6
    exact h (by linarith)

lemma code_strictMono : StrictMono code := by
  intro x y hxy
  have hfl := Int.floor_mono hxy.le
  rw [code, code]
  rcases hfl.lt_or_eq with h | h
  · split_ifs <;> exact mk_lt_mk.2 (.inl h)
  have hfr : Int.fract x < Int.fract y := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, h]; linarith
  have hy : Int.fract y ≠ 0 := ((Int.fract_nonneg x).trans_lt hfr).ne'
  rw [ite_eq_right hy]
  split_ifs with hx
  · exact mk_lt_mk.2 (.inr ⟨h, .inl (one_le_floor_lift y)⟩)
  · have hl : lift x < lift y :=
      inv_strictAnti₀ (sub_pos.2 (Int.fract_lt_one y)) (by linarith)
    refine mk_lt_mk.2 (.inr ⟨h, ?_⟩)
    rcases (Nat.floor_mono hl.le).lt_or_eq with h1 | h1
    · exact .inl h1
    · refine .inr ⟨h1, ?_⟩
      have h2 := sub_floor_mem (zero_le_one.trans (one_le_lift x))
      have h3 := sub_floor_mem (zero_le_one.trans (one_le_lift y))
      rw [← h1] at h3 ⊢
      exact exists_digit_lt (one_le_floor_lift x) h2 h3 (by linarith)

lemma exists_code_eq {z : Code} (hz : IsCode z) : ∃ x, code x = z := by
  obtain ⟨N, rfl⟩ | ⟨N, n, k, rfl, hn, hk, hk'⟩ := hz
  · exact ⟨N, by simp [code]⟩
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 := value_nonneg n k
    have h1 := value_lt_one hk
    have hu : 1 < n + value n k := by
      rcases hk' with h | ⟨i, hi⟩
      · have : (2 : ℝ) ≤ n := by exact_mod_cast h
        linarith
      · linarith [value_pos hn hk.1 hi]
    set u := n + value n k with hudef
    have hu1 : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
    have hu0 : 0 < u⁻¹ := by positivity
    have hfl : ⌊(N : ℝ) + (1 - u⁻¹)⌋ = N := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩, add_zero]
    have hfr : Int.fract ((N : ℝ) + (1 - u⁻¹)) = 1 - u⁻¹ := by
      rw [← Int.self_sub_floor, hfl]; ring
    have hli : lift ((N : ℝ) + (1 - u⁻¹)) = u := by
      rw [lift, hfr, sub_sub_cancel, inv_inv]
    have hun : ⌊u⌋₊ = n := (Nat.floor_eq_iff (by linarith)).2 ⟨by linarith, by linarith⟩
    refine ⟨N + (1 - u⁻¹), ?_⟩
    rw [code, ite_eq_right (by rw [hfr]; linarith), hfl, hli, hun, hudef, add_sub_cancel_left,
      digit_value hn hk]

/-- The operation: add the codes. -/
noncomputable def codeOp (x y : ℝ) : ℝ :=
  (exists_code_eq ((isCode_code x).add (isCode_code y))).choose

@[simp] lemma code_codeOp (x y : ℝ) : code (codeOp x y) = code x + code y :=
  (exists_code_eq ((isCode_code x).add (isCode_code y))).choose_spec

lemma isBisym_codeOp : IsBisym codeOp where
  bisymm x y u v := code_strictMono.injective (by simp only [code_codeOp]; abel)
  symm x y := code_strictMono.injective (by simp only [code_codeOp]; abel)
  strictMono c x y h := code_strictMono.lt_iff_lt.1 (by
    simp only [code_codeOp]
    exact add_lt_add_right (code_strictMono h) _)

lemma code_zero : code 0 = 0 := by
  rw [code, ite_eq_left Int.fract_zero, Int.floor_zero]; rfl

/-- An upper bound of a code stays an upper bound if only late digits change. -/
lemma exists_lt_of_mk_lt {N : ℤ} {n : ℕ} {k : ℕ → ℕ} {z : Code} (h : mk N n k < z) :
    ∃ i, ∀ k' : ℕ → ℕ, (∀ j ≤ i, k' j = k j) → mk N n k' < z := by
  obtain ⟨M, m, l, rfl⟩ : ∃ M m l, z = mk M m l :=
    ⟨(ofLex z).1, (ofLex (ofLex z).2).1, ofLex (ofLex (ofLex z).2).2, rfl⟩
  rcases mk_lt_mk.1 h with h | ⟨h, h' | ⟨h', i, hi, hi'⟩⟩
  · exact ⟨0, fun _ _ ↦ mk_lt_mk.2 (.inl h)⟩
  · exact ⟨0, fun _ _ ↦ mk_lt_mk.2 (.inr ⟨h, .inl h'⟩)⟩
  · refine ⟨i, fun k' hk' ↦ mk_lt_mk.2 (.inr ⟨h, .inr ⟨h', i, fun j hj ↦ ?_, ?_⟩⟩)⟩
    · rw [hk' j hj.le, hi j hj]
    · rwa [hk' i le_rfl]

lemma exists_mk_of_fract_ne_zero {x : ℝ} (hx : Int.fract x ≠ 0) :
    ∃ N n k, code x = mk N n k ∧ 1 ≤ n ∧ IsDigits n k ∧ (2 ≤ n ∨ ∃ i, k i ≠ 0) := by
  obtain ⟨N, h⟩ | h := isCode_code x
  · rw [code, ite_eq_right hx] at h
    have := one_le_floor_lift x
    have := (mk_inj h).2.1
    omega
  · exact h

lemma IsDigits.update {n : ℕ} {k : ℕ → ℕ} (hk : IsDigits n k) {j c : ℕ} (hc : c ≤ n) :
    IsDigits n (Function.update k j c) := by
  constructor
  · intro i
    rcases eq_or_ne i j with rfl | h
    · simpa using hc
    · simpa [h] using hk.1 i
  · refine (hk.2.and_eventually (eventually_gt_atTop j)).mono fun i hi ↦ ?_
    rw [Function.update_of_ne hi.2.ne']
    exact hi.1

/-- Every section at a non-integer is discontinuous somewhere in each interval. -/
lemma exists_not_continuousAt {y : ℝ} (hy : Int.fract y ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ¬ContinuousAt (fun x ↦ codeOp x y) x := by
  by_contra! hcon
  obtain ⟨c, hc, hac, hcb⟩ := exists_irrational_btwn hab
  have hc0 : Int.fract c ≠ 0 := fun h ↦ hc ⟨⌊c⌋, by
    have := Int.self_sub_floor c
    push_cast; linarith⟩
  obtain ⟨N, n, k, hcode, hn, hk, -⟩ := exists_mk_of_fract_ne_zero hc0
  obtain ⟨M, m, l, hcodey, hm, hl, -⟩ := exists_mk_of_fract_ne_zero hy
  obtain ⟨i, hi⟩ := exists_lt_of_mk_lt (hcode ▸ code_strictMono hcb)
  obtain ⟨j, hj, hjn⟩ := frequently_atTop.1 hk.2 (i + 1)
  obtain ⟨j', hj', hjm⟩ := frequently_atTop.1 hl.2 (j + 1)
  obtain ⟨c', hc'⟩ := exists_code_eq (z := mk N n (Function.update k j (k j + 1)))
    (.inr ⟨_, _, _, rfl, hn, hk.update hjn, .inr ⟨j, by simp⟩⟩)
  obtain ⟨z, hz⟩ := exists_code_eq
    (z := mk (N + M) (n + m) (Function.update (k + l) j' (n + l j' + 1)))
    (.inr ⟨_, _, _, rfl, by omega, (hk.add hl).update (by omega), .inl (by omega)⟩)
  have h1 : c < c' := code_strictMono.lt_iff_lt.1 (by
    rw [hcode, hc']
    refine mk_lt_mk.2 (.inr ⟨rfl, .inr ⟨rfl, j, fun i hi ↦ ?_, by simp⟩⟩)
    rw [Function.update_of_ne hi.ne])
  have h2 : c' < b := code_strictMono.lt_iff_lt.1 (by
    rw [hc']
    refine hi _ fun i' hi' ↦ ?_
    rw [Function.update_of_ne (by omega)])
  have h3 : codeOp c y < z := code_strictMono.lt_iff_lt.1 (by
    rw [code_codeOp, hcode, hcodey, hz, mk_add]
    refine mk_lt_mk.2 (.inr ⟨rfl, .inr ⟨rfl, j', fun i hi ↦ ?_, ?_⟩⟩)
    · rw [Function.update_of_ne hi.ne]
    · have := hk.1 j'
      simp only [Function.update_self, Pi.add_apply]
      omega)
  have h4 : z < codeOp c' y := code_strictMono.lt_iff_lt.1 (by
    rw [code_codeOp, hc', hcodey, hz, mk_add]
    refine mk_lt_mk.2 (.inr ⟨rfl, .inr ⟨rfl, j, fun i hi ↦ ?_, ?_⟩⟩)
    · rw [Function.update_of_ne (by omega), Pi.add_apply, Pi.add_apply,
        Function.update_of_ne hi.ne]
    · rw [Function.update_of_ne (by omega), Pi.add_apply, Pi.add_apply, Function.update_self]
      omega)
  have hcont : ContinuousOn (fun x ↦ codeOp x y) (Icc c c') := fun x hx ↦
    (hcon x ⟨hac.trans_le hx.1, hx.2.trans_lt h2⟩).continuousWithinAt
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc h1.le hcont ⟨h3.le, h4.le⟩
  have h5 : code x + mk M m l = mk (N + M) (n + m) (Function.update (k + l) j' (n + l j' + 1)) := by
    rw [← hz, ← hcodey, ← code_codeOp, ← hx]
  obtain ⟨N', hN'⟩ | ⟨N', n', k', hN', -, hk', -⟩ := isCode_code x
  · rw [hN', mk_add] at h5
    have := (mk_inj h5).2.1
    omega
  · rw [hN', mk_add] at h5
    obtain ⟨-, h6, h7⟩ := mk_inj h5
    have h8 := congrFun h7 j'
    simp only [Function.update_self, Pi.add_apply] at h8
    have := hk'.1 j'
    omega

/-- The operation is not continuous at its reflexive point. -/
lemma not_continuousAt_zero : ¬ContinuousAt (fun z : ℝ × ℝ ↦ codeOp z.1 z.2) (0, 0) := by
  intro hcon
  obtain ⟨z, hz⟩ := exists_code_eq (z := mk 0 2 0) (.inr ⟨_, _, _, rfl, by omega,
    ⟨fun _ ↦ Nat.zero_le _, .of_forall fun _ ↦ Nat.two_pos⟩, .inl le_rfl⟩)
  have hz0 : 0 < z := code_strictMono.lt_iff_lt.1 (by
    rw [hz, code_zero]
    exact mk_lt_mk.2 (.inr ⟨rfl, .inl Nat.two_pos⟩))
  have h00 : codeOp 0 0 = 0 :=
    code_strictMono.injective (by rw [code_codeOp, code_zero, zero_add])
  have h1 : ContinuousAt (fun x : ℝ ↦ codeOp x x) 0 :=
    ContinuousAt.comp (f := fun x : ℝ ↦ (x, x)) (g := fun z : ℝ × ℝ ↦ codeOp z.1 z.2) hcon
      (by fun_prop)
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), codeOp x x < z ∧ x ∈ Ioo (0 : ℝ) 1 :=
    ((h1.eventually_lt continuousAt_const (by simpa [h00] using hz0)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)
  obtain ⟨x, hx, hx0, hx1⟩ := h2.exists
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hx0.le, hx1⟩
  have hfr : Int.fract x ≠ 0 := by rw [← Int.self_sub_floor, hfl]; simpa using hx0.ne'
  have h3 := code_strictMono hx
  have h4 := one_le_floor_lift x
  rw [code_codeOp, hz, code, ite_eq_right hfr, hfl, mk_add] at h3
  rcases mk_lt_mk.1 h3 with h | ⟨-, h | ⟨-, i, -, h⟩⟩
  · exact absurd h (by simp)
  · omega
  · exact absurd h (Nat.not_lt_zero _)

end BisymmetricReflexivity
