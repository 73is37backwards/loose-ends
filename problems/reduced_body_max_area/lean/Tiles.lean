module

public import problems.reduced_body_max_area.lean.Expr

@[expose] public section

/-! Covering a region by boxes on which the packed test succeeds. -/

namespace ReducedBody.Pack

/-- The square `[i / 4, (i + 1) / 4] × [j / 4, (j + 1) / 4]` with `m r`, `nb` and `2 nh` cells;
the first side is tested in `m` parts. -/
structure Tile where
  i : Nat
  j : Nat
  m : Nat
  r : Nat
  nb : Nat
  nh : Nat

def Tile.box (t : Tile) (c : Nat) : Box :=
  ⟨4 * (t.m * t.r), (t.i * t.m + c) * t.r, t.r, 4 * t.nb, t.j * t.nb, t.nb, t.nh, 0, 2 * t.nh⟩

def units (tl : List Tile) : List (Tile × Nat) :=
  tl.flatMap fun t => (List.range t.m).map fun c => (t, c)

def unitOK (L : Lay) (ts : List (List T)) (x : Tile × Nat) : Bool := test L ts (x.1.box x.2)

def chunk (L : Lay) (ts : List (List T)) (tl : List Tile) (s n : Nat) : Bool :=
  (((units tl).drop s).take n).all (unitOK L ts)

def Upto (L : Lay) (ts : List (List T)) (tl : List Tile) (s : Nat) : Prop :=
  ∀ x ∈ (units tl).take s, unitOK L ts x = true

theorem Upto.zero {L : Lay} {ts : List (List T)} {tl : List Tile} : Upto L ts tl 0 := by
  simp [Upto]

theorem Upto.step {L : Lay} {ts : List (List T)} {tl : List Tile} {s : Nat} (h : Upto L ts tl s)
    {n : Nat} (hc : chunk L ts tl s n = true) : Upto L ts tl (s + n) := by
  intro x hx
  rw [List.take_add, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h x hx
  · exact List.all_eq_true.1 hc x hx

def coverRow (tl : List Tile) (i m : Nat) : Bool :=
  allN (fun j => tl.any fun t => Nat.beq t.i i && Nat.beq t.j j && Nat.ble 1 t.m) m

/-- all squares below the diagonal are present -/
def cover2 (tl : List Tile) (n : Nat) : Bool := allN (fun i => coverRow tl i (i + 1)) n
/-- all squares on the first axis are present -/
def cover1 (tl : List Tile) (n : Nat) : Bool := allN (fun i => coverRow tl i 1) n

def Pos (ts : List (List T)) (a b z : ℝ) : Prop :=
  ∃ t ∈ ts, ∀ q ∈ t, 0 ≤ ev3 q.p a b z ∧ (q.e = 1 → 0 < ev3 q.p a b z)

theorem idx (n : ℕ) (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ n) :
    ((min ⌊x⌋₊ (n - 1) : ℕ) : ℝ) ≤ x ∧ x ≤ ((min ⌊x⌋₊ (n - 1) : ℕ) : ℝ) + 1 := by
  have a := Nat.floor_le h0
  have b := Nat.lt_floor_add_one x
  refine ⟨le_trans (by exact_mod_cast min_le_left _ _) a, ?_⟩
  rcases min_cases ⌊x⌋₊ (n - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact b.le
  · have : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rwa [this]

theorem tile_pos {L : Lay} {ts : List (List T)} {tl : List Tile} {s : ℕ} (h : Upto L ts tl s)
    (hs : (units tl).length ≤ s) {i j : ℕ}
    (hc : (tl.any fun t => Nat.beq t.i i && Nat.beq t.j j && Nat.ble 1 t.m) = true) {a b z : ℝ}
    (ha : (i : ℝ) ≤ 4 * a) (ha' : 4 * a ≤ i + 1) (hb : (j : ℝ) ≤ 4 * b) (hb' : 4 * b ≤ j + 1)
    (hz : 0 ≤ z) (hz' : z ≤ 2) : Pos ts a b z := by
  obtain ⟨t, ht, h1⟩ := List.any_eq_true.1 hc
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h1
  obtain ⟨⟨rfl, rfl⟩, hm⟩ := h1
  obtain ⟨c, hcm, x, y, hx, hy, hxy, e⟩ := cell_exists t.m (t.i * t.m) t.m hm (4 * a)
    (by push_cast; nlinarith [(Nat.cast_nonneg t.m : (0 : ℝ) ≤ t.m)])
    (by push_cast; nlinarith [(Nat.cast_nonneg t.m : (0 : ℝ) ≤ t.m)])
  have hu : (t, c) ∈ units tl :=
    List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨c, List.mem_range.2 hcm, rfl⟩⟩
  have h2 := h (t, c) (by rwa [List.take_of_length_le hs])
  refine test_sound h2 ?_
  have hr : (0 : ℝ) ≤ t.r := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ t.nb := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ t.nh := Nat.cast_nonneg _
  unfold Box.Mem Tile.box
  push_cast at e ⊢
  obtain rfl : x = 1 - y := by linarith
  have e1 : (t.m : ℝ) * (4 * a) = t.i * t.m + c + y := by rw [e]; ring
  have e2 : 4 * ((t.m : ℝ) * t.r) * a = (t.i * t.m + c) * t.r + y * t.r := by
    linear_combination (t.r : ℝ) * e1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith
  · nlinarith
  · nlinarith
  · positivity
  · nlinarith

theorem cover2_pos {L : Lay} {ts : List (List T)} {tl : List Tile} {s n : ℕ} (h : Upto L ts tl s)
    (hs : (units tl).length ≤ s) (hc : cover2 tl n = true) (hn : 0 < n) {a b z : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) (ha : 4 * a ≤ n) (hz : 0 ≤ z) (hz' : z ≤ 2) : Pos ts a b z := by
  have i1 := idx n hn (by linarith : 0 ≤ 4 * a) ha
  have i2 := idx n hn (by linarith : 0 ≤ 4 * b) (by linarith)
  have h1 := allN_get _ _ hc (min ⌊4 * a⌋₊ (n - 1)) (by omega)
  have h2 := allN_get _ _ h1 (min ⌊4 * b⌋₊ (n - 1))
    (by have := Nat.floor_mono (by linarith : 4 * b ≤ 4 * a); omega)
  exact tile_pos h hs h2 i1.1 i1.2 i2.1 i2.2 hz hz'

theorem cover1_pos {L : Lay} {ts : List (List T)} {tl : List Tile} {s n : ℕ} (h : Upto L ts tl s)
    (hs : (units tl).length ≤ s) (hc : cover1 tl n = true) (hn : 0 < n) {a z : ℝ} (h0 : 0 ≤ a)
    (ha : 4 * a ≤ n) (hz : 0 ≤ z) (hz' : z ≤ 2) : Pos ts a 0 z := by
  have i1 := idx n hn (by linarith : 0 ≤ 4 * a) ha
  have h1 := allN_get _ _ hc (min ⌊4 * a⌋₊ (n - 1)) (by omega)
  have h2 := allN_get _ _ h1 0 (by omega)
  exact tile_pos h hs h2 i1.1 i1.2 (by simp) (by simp) hz hz'

abbrev ES := List (List (E × Nat))

def rep1 : List T → List (E × Nat) → Bool
  | [], e => e.isEmpty
  | t :: s, e => match e with
    | [] => false
    | e :: r => Nat.beq t.e e.2 && eq3 t.p e.1.poly && rep1 s r

/-- The test polynomials represent the given expressions. -/
def reps : List (List T) → ES → Bool
  | [], e => e.isEmpty
  | t :: s, e => match e with
    | [] => false
    | e :: r => rep1 t e && reps s r

theorem rep1_sound (t : List T) (e : List (E × ℕ)) (h : rep1 t e = true) (a b z : ℝ)
    (H : ∀ q ∈ t, 0 ≤ ev3 q.p a b (z + 1) ∧ (q.e = 1 → 0 < ev3 q.p a b (z + 1))) :
    ∀ x ∈ e, 0 ≤ x.1.ev a b z ∧ (x.2 = 1 → 0 < x.1.ev a b z) := by
  induction t generalizing e with
  | nil => simp [rep1] at h; simp [h]
  | cons t s ih =>
    cases e with
    | nil => simp [rep1] at h
    | cons e r =>
    simp only [rep1, Bool.and_eq_true, Nat.beq_eq] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [← E.sound, ← eq3_ev _ _ h.1.2, ← h.1.1]
      exact H t (by simp)
    · exact ih _ h.2 (fun q hq => H q (by simp [hq])) x hx

theorem reps_sound (ts : List (List T)) (es : ES) (h : reps ts es = true) (a b z : ℝ)
    (H : Pos ts a b (z + 1)) :
    ∃ e ∈ es, ∀ x ∈ e, 0 ≤ x.1.ev a b z ∧ (x.2 = 1 → 0 < x.1.ev a b z) := by
  induction ts generalizing es with
  | nil => obtain ⟨t, ht, -⟩ := H; simp at ht
  | cons t s ih =>
    cases es with
    | nil => simp [reps] at h
    | cons e r =>
    simp only [reps, Bool.and_eq_true] at h
    obtain ⟨t', ht, h1⟩ := H
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨e, by simp, rep1_sound _ _ h.1 _ _ _ h1⟩
    · obtain ⟨e', he, h2⟩ := ih _ h.2 ⟨t', ht, h1⟩
      exact ⟨e', by simp [he], h2⟩

end ReducedBody.Pack
