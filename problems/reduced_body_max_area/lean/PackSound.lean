module

public import problems.reduced_body_max_area.lean.PackEval
public import Mathlib.Data.List.GetD

@[expose] public section

/-! Soundness of the packed test. -/

namespace ReducedBody.Pack
open Finset

def sz1 : P1 → ℕ
  | [] => 0
  | c :: s => c.natAbs + sz1 s
def sz2 : P2 → ℕ
  | [] => 0
  | c :: s => sz1 c + sz2 s
def sz3 : P3 → ℕ
  | [] => 0
  | c :: s => sz2 c + sz3 s

theorem sz1_sum (s : P1) (N : ℕ) (h : s.length ≤ N) :
    ∑ n ∈ range N, (s.getD n 0).natAbs = sz1 s := by
  induction s generalizing N with
  | nil => simp [sz1]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', sz1, ← ih M (by simpa using h), add_comm]
    simp

theorem sz2_sum (s : P2) (N : ℕ) (h : s.length ≤ N) :
    ∑ n ∈ range N, sz1 (s.getD n []) = sz2 s := by
  induction s generalizing N with
  | nil => simp [sz2, sz1]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', sz2, ← ih M (by simpa using h), add_comm]
    simp

theorem sz3_sum (s : P3) (N : ℕ) (h : s.length ≤ N) :
    ∑ n ∈ range N, sz2 (s.getD n []) = sz3 s := by
  induction s generalizing N with
  | nil => simp [sz3, sz2]
  | cons c s ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', sz3, ← ih M (by simpa using h), add_comm]
    simp

def len2 (p : P2) (db dz : ℕ) : Bool := p.length ≤ db + 1 && p.all fun r => r.length ≤ dz + 1

/-- Largest value of `mono` at `Y = 1` on a strip. -/
def top (D v n d : ℕ) : ℕ := (2 * (v + n) + 2 * D) ^ d

structure T.OK (L : Lay) (B : Box) (q : T) : Prop where
  la : q.p.length ≤ q.da + 1
  lb : ∀ r ∈ q.p, len2 r q.db q.dz = true
  e : q.e ≤ 1
  eb : q.db + 1 ≤ L.eb
  ez : q.dz + 1 ≤ L.ez
  wa : top B.Da B.u B.na q.da < 2 ^ L.wa
  w : sz3 q.p * (top B.Da B.u B.na q.da * (top B.Db B.v B.nb q.db * top B.Dz B.t B.nz q.dz))
    < 2 ^ (L.w - 1)

theorem mono_top (D v n d k u : ℕ) (hk : k ≤ d) (hu : u < v + n) : mono D u d k 1 ≤ top D v n d := by
  unfold mono top
  calc _ ≤ (2 * (v + n) + 2 * D) ^ k * (2 * (v + n) + 2 * D) ^ (d - k) := by
        refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (Nat.pow_le_pow_left ?_ _) <;> omega
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem bs_top (D v n d k e s : ℕ) (hk : k ≤ d) (hs : s < n * e) :
    bs D v d k e s ≤ top D v n d := by
  unfold bs
  rcases Nat.lt_or_ge d (s % e) with h | h
  · rw [bc_zero _ _ _ _ _ hk h]; exact Nat.zero_le _
  · refine (bc_le _ _ _ _ _ hk h).trans (mono_top _ _ _ _ _ _ hk ?_)
    have := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hs : s < e * n)
    omega

/-- the coefficients -/
def cf (p : P3) (k m n : ℕ) : ℤ := ((p.getD k []).getD m []).getD n 0

theorem T.OK.row {L : Lay} {B : Box} {q : T} (h : q.OK L B) (k : ℕ) :
    (q.p.getD k []).length ≤ q.db + 1 ∧ ∀ m, ((q.p.getD k []).getD m []).length ≤ q.dz + 1 := by
  rcases Nat.lt_or_ge k q.p.length with hk | hk
  · have := h.lb _ (List.getElem_mem hk)
    simp only [len2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    rw [List.getD_eq_getElem _ _ hk]
    refine ⟨this.1, fun m => ?_⟩
    rcases Nat.lt_or_ge m (q.p[k]).length with hm | hm
    · rw [List.getD_eq_getElem _ _ hm]
      exact this.2 _ (List.getElem_mem hm)
    · rw [List.getD_eq_default _ _ hm]; simp
  · rw [List.getD_eq_default _ _ hk]; simp

theorem T.OK.sz {L : Lay} {B : Box} {q : T} (h : q.OK L B) :
    ∑ k ∈ range (q.da + 1), ∑ m ∈ range (q.db + 1), ∑ n ∈ range (q.dz + 1), (cf q.p k m n).natAbs
      = sz3 q.p := by
  rw [← sz3_sum _ _ h.la]
  refine sum_congr rfl fun k _ => ?_
  rw [← sz2_sum _ _ (h.row k).1]
  exact sum_congr rfl fun m _ => sz1_sum _ _ ((h.row k).2 m)

theorem T.OK.ev {L : Lay} {B : Box} {q : T} (h : q.OK L B) (a b z : ℝ) :
    ev3 q.p a b z = ∑ k ∈ range (q.da + 1), (∑ m ∈ range (q.db + 1), ∑ n ∈ range (q.dz + 1),
      (cf q.p k m n : ℝ) * b ^ m * z ^ n) * a ^ k := by
  rw [ev3_sum _ _ _ _ _ h.la]
  refine sum_congr rfl fun k _ => ?_
  rw [ev2_sum _ _ _ _ (h.row k).1]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [ev1_sum _ _ _ ((h.row k).2 m), sum_mul]
  exact sum_congr rfl fun n _ => by unfold cf; ring

/-- Bernstein coefficients on a cell, for the coefficient of `a ^ k`. -/
noncomputable def om (B : Box) (q : T) (v t k j l : ℕ) : ℤ :=
  ∑ m ∈ range (q.db + 1), ∑ n ∈ range (q.dz + 1),
    cf q.p k m n * bc B.Db v q.db m j * bc B.Dz t q.dz n l

/-- Bernstein coefficients on a cell. -/
noncomputable def dl (B : Box) (q : T) (u v t i j l : ℕ) : ℤ :=
  ∑ k ∈ range (q.da + 1), om B q v t k j l * bc B.Da u q.da k i

theorem cell {D v d k : ℕ} (hk : k ≤ d) {a x y : ℝ} (hxy : x + y = 1)
    (ha : D * a = v * x + (v + 1) * y) :
    ∑ i ∈ range (d + 1), (bc D v d k i : ℝ) * (x ^ (d - i) * y ^ i) = a ^ k * (D : ℝ) ^ d := by
  rw [← mono_real D v d k hk, ← ha, hxy, mul_one, mul_pow, mul_right_comm, ← pow_add,
    show k + (d - k) = d by omega, mul_comm]

theorem pull {R : Type*} [CommRing R] (J L K : Finset ℕ) (o : ℕ → ℕ → ℕ → R) (A : ℕ → R)
    (w : ℕ → ℕ → R) : ∑ j ∈ J, ∑ l ∈ L, (∑ k ∈ K, o k j l * A k) * w j l =
      ∑ k ∈ K, (∑ j ∈ J, ∑ l ∈ L, o k j l * w j l) * A k := by
  simp only [sum_mul]
  rw [sum_comm]
  have : ∀ j ∈ J, ∑ l ∈ L, ∑ k ∈ K, o k j l * A k * w j l =
      ∑ k ∈ K, ∑ l ∈ L, o k j l * w j l * A k := fun j _ => by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [sum_comm, sum_congr rfl this, sum_comm]

theorem T.OK.dl_ev {L : Lay} {B : Box} {q : T} (h : q.OK L B) (u v t : ℕ) (a b z : ℝ)
    (x0 x1 y0 y1 z0 z1 : ℝ) (hx : x0 + x1 = 1) (hy : y0 + y1 = 1) (hz : z0 + z1 = 1)
    (ha : B.Da * a = u * x0 + (u + 1) * x1) (hb : B.Db * b = v * y0 + (v + 1) * y1)
    (hc : B.Dz * z = t * z0 + (t + 1) * z1) :
    ev3 q.p a b z * ((B.Da : ℝ) ^ q.da * ((B.Db : ℝ) ^ q.db * (B.Dz : ℝ) ^ q.dz)) =
      ∑ i ∈ range (q.da + 1), (∑ j ∈ range (q.db + 1), ∑ l ∈ range (q.dz + 1),
        (dl B q u v t i j l : ℝ) * (y0 ^ (q.db - j) * y1 ^ j * (z0 ^ (q.dz - l) * z1 ^ l))) *
          (x0 ^ (q.da - i) * x1 ^ i) := by
  simp only [dl]
  push_cast
  simp only [pull (range (q.db + 1)) (range (q.dz + 1)) (range (q.da + 1))
    (fun k j l => (om B q v t k j l : ℝ))]
  rw [swap1, h.ev, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ q.da := by simp at hk; omega
  rw [cell hk hx ha]
  have : ∑ j ∈ range (q.db + 1), ∑ l ∈ range (q.dz + 1), (om B q v t k j l : ℝ) *
      (y0 ^ (q.db - j) * y1 ^ j * (z0 ^ (q.dz - l) * z1 ^ l)) =
      (∑ m ∈ range (q.db + 1), ∑ n ∈ range (q.dz + 1), (cf q.p k m n : ℝ) * b ^ m * z ^ n) *
        ((B.Db : ℝ) ^ q.db * (B.Dz : ℝ) ^ q.dz) := by
    simp only [om]
    push_cast
    rw [swap2 (range (q.db + 1)) (range (q.dz + 1)) (range (q.db + 1)) (range (q.dz + 1))
      (fun m n => (cf q.p k m n : ℝ)) (fun m j => (bc B.Db v q.db m j : ℝ))
      (fun n l => (bc B.Dz t q.dz n l : ℝ)), sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [cell (by simp at hm; omega) hy hb, cell (by simp at hn; omega) hz hc]
    ring
  rw [this]
  ring

theorem mono_sum_pos (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) :
    0 < ∑ i ∈ range (d + 1), x ^ (d - i) * y ^ i := by
  have h0 : ∀ i ∈ range (d + 1), 0 ≤ x ^ (d - i) * y ^ i := fun i _ => by positivity
  rcases hx.eq_or_lt with h1 | h1
  · refine sum_pos' h0 ⟨d, by simp, ?_⟩
    rw [← h1, zero_add] at h
    simp [h]
  · exact sum_pos' h0 ⟨0, by simp, by simp; positivity⟩

theorem T.OK.pos {L : Lay} {B : Box} {q : T} (h : q.OK L B) (u v t : ℕ) (a b z : ℝ)
    (x0 x1 y0 y1 z0 z1 : ℝ) (hx : x0 + x1 = 1) (hy : y0 + y1 = 1) (hz : z0 + z1 = 1)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1)
    (ha : B.Da * a = u * x0 + (u + 1) * x1) (hb : B.Db * b = v * y0 + (v + 1) * y1)
    (hc : B.Dz * z = t * z0 + (t + 1) * z1) (hDa : 0 < B.Da) (hDb : 0 < B.Db) (hDz : 0 < B.Dz)
    (hd : ∀ i ≤ q.da, ∀ j ≤ q.db, ∀ l ≤ q.dz, (q.e : ℤ) ≤ dl B q u v t i j l) :
    0 ≤ ev3 q.p a b z ∧ (q.e = 1 → 0 < ev3 q.p a b z) := by
  have hD : (0 : ℝ) < (B.Da : ℝ) ^ q.da * ((B.Db : ℝ) ^ q.db * (B.Dz : ℝ) ^ q.dz) := by positivity
  have e := h.dl_ev u v t a b z x0 x1 y0 y1 z0 z1 hx hy hz ha hb hc
  have key : (q.e : ℝ) * ((∑ j ∈ range (q.db + 1), y0 ^ (q.db - j) * y1 ^ j) *
      (∑ l ∈ range (q.dz + 1), z0 ^ (q.dz - l) * z1 ^ l) *
      ∑ i ∈ range (q.da + 1), x0 ^ (q.da - i) * x1 ^ i) ≤
      ev3 q.p a b z * ((B.Da : ℝ) ^ q.da * ((B.Db : ℝ) ^ q.db * (B.Dz : ℝ) ^ q.dz)) := by
    rw [e, sum_mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_right (sum_le_sum fun j hj => ?_) (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hd i (by simp at hi; omega) j (by simp at hj; omega) l (by simp at hl; omega)
  have p := mul_pos (mul_pos (mono_sum_pos q.db hy0 hy1 hy) (mono_sum_pos q.dz hz0 hz1 hz))
    (mono_sum_pos q.da hx0 hx1 hx)
  constructor
  · refine nonneg_of_mul_nonneg_left (le_trans ?_ key) hD
    positivity
  · intro he
    rw [he, Nat.cast_one, one_mul] at key
    by_contra hn
    exact absurd (p.trans_le key)
      (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hD.le))

end ReducedBody.Pack
