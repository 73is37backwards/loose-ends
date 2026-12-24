module

public import problems.reduced_body_max_area.lean.Tiles

@[expose] public section

/-! Positivity of a polynomial on a region given by inequalities, by subdivision of a box.
On each part one uses the polynomial itself, a violated inequality, or affine multipliers. -/

namespace ReducedBody.Pack

inductive Tr
  | pos
  | neg (i : Nat)
  | mul (D : Int) (ms : List (Nat × Int × Int × Int × Int))
  | sa (l r : Tr)
  | sb (l r : Tr)
  | sz (l r : Tr)

def force3 {β : Type} : P3 → (P3 → β) → β := forceL (forceL (forceL forceI))

theorem force3_eq {β : Type} (p : P3) (k : P3 → β) : force3 p k = k p :=
  forceL_eq _ (forceL_eq _ (forceL_eq _ forceI_eq)) _ _

def lenb (p : P3) : Nat := p.foldr (fun r n => Nat.max r.length n) 0
def lenz (p : P3) : Nat := p.foldr (fun r n => Nat.max (r.foldr (fun s n => Nat.max s.length n) 0) n) 0

def mkT (p : P3) (e : Nat) : T := ⟨p, p.length - 1, lenb p - 1, lenz p - 1, e⟩

/-- `m₀ + m₁ a + m₂ b + m₃ z` -/
def aff (m : Int × Int × Int × Int) : P3 := [[[m.1, m.2.2.2], [m.2.2.1]], [[m.2.1]]]

def mulp (p : P3) (cs : List P3) (D : Int) : List (Nat × Int × Int × Int × Int) → P3
  | [] => mul3 [[[D]]] p
  | m :: ms => add3 (mul3 (mul3 [[[-1]]] (aff m.2)) (cs.getD m.1 [])) (mulp p cs D ms)

def Box.a0 (B : Box) : Box := { B with Da := 2 * B.Da, u := 2 * B.u }
def Box.a1 (B : Box) : Box := { B with Da := 2 * B.Da, u := 2 * B.u + 1 }
def Box.b0 (B : Box) : Box := { B with Db := 2 * B.Db, v := 2 * B.v }
def Box.b1 (B : Box) : Box := { B with Db := 2 * B.Db, v := 2 * B.v + 1 }
def Box.z0 (B : Box) : Box := { B with Dz := 2 * B.Dz, t := 2 * B.t }
def Box.z1 (B : Box) : Box := { B with Dz := 2 * B.Dz, t := 2 * B.t + 1 }

def posI : Int → Bool
  | .ofNat n => Nat.ble 1 n
  | .negSucc _ => false

theorem posI_pos {D : Int} (h : posI D = true) : (0 : ℝ) < D := by
  cases D with
  | ofNat n => rw [posI, Nat.ble_eq] at h; simpa using Nat.pos_of_ne_zero (by omega)
  | negSucc n => simp [posI] at h

def chk (L : Lay) (p : P3) (cs : List P3) : Tr → Box → Bool
  | .pos, B => test L [[mkT p 0]] B
  | .neg i, B => force3 (mul3 [[[-1]]] (cs.getD i [])) fun q => test L [[mkT q 1]] B
  | .mul D ms, B => posI D &&
      force3 (mulp p cs D ms) fun q => test L [mkT q 0 :: ms.map fun m => mkT (aff m.2) 0] B
  | .sa l r, B => chk L p cs l B.a0 && chk L p cs r B.a1
  | .sb l r, B => chk L p cs l B.b0 && chk L p cs r B.b1
  | .sz l r, B => chk L p cs l B.z0 && chk L p cs r B.z1

theorem aff_ev (m : Int × Int × Int × Int) (a b z : ℝ) :
    ev3 (aff m) a b z = m.1 + m.2.1 * a + m.2.2.1 * b + m.2.2.2 * z := by
  simp [aff, ev3, ev2, ev1]; ring

theorem mulp_le (p : P3) (cs : List P3) (D : Int) (ms : List (Nat × Int × Int × Int × Int))
    (a b z : ℝ) (hc : ∀ i, 0 ≤ ev3 (cs.getD i []) a b z) (hm : ∀ m ∈ ms, 0 ≤ ev3 (aff m.2) a b z) :
    ev3 (mulp p cs D ms) a b z ≤ D * ev3 p a b z := by
  induction ms with
  | nil => rw [mulp, ev3_mul]; simp [ev3, ev2, ev1]
  | cons m ms ih =>
    have h1 := ih fun m' hm' => hm m' (by simp [hm'])
    have h2 := mul_nonneg (hm m (by simp)) (hc m.1)
    have e : ev3 [[[(-1 : Int)]]] a b z = -1 := by simp [ev3, ev2, ev1]
    rw [mulp, ev3_add, ev3_mul, ev3_mul, e]
    linarith

theorem half_cases {D u : ℕ} {x : ℝ} (h1 : (u : ℝ) ≤ D * x) (h2 : D * x ≤ u + (1 : ℕ)) :
    ((2 * u : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) * x ∧ ((2 * D : ℕ) : ℝ) * x ≤ ((2 * u : ℕ) : ℝ) + (1 : ℕ) ∨
    ((2 * u + 1 : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) * x ∧
      ((2 * D : ℕ) : ℝ) * x ≤ ((2 * u + 1 : ℕ) : ℝ) + (1 : ℕ) := by
  push_cast at *
  rcases le_total (2 * D * x) (2 * u + 1) with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem chk_sound (L : Lay) (p : P3) (cs : List P3) (t : Tr) (B : Box) (h : chk L p cs t B = true)
    (ha : B.na = 1) (hb : B.nb = 1) (hz : B.nz = 1) {a b z : ℝ} (hm : B.Mem a b z)
    (hc : ∀ i, 0 ≤ ev3 (cs.getD i []) a b z) : 0 ≤ ev3 p a b z := by
  induction t generalizing B with
  | pos =>
    obtain ⟨t, ht, h1⟩ := test_sound h hm
    obtain rfl := List.mem_singleton.1 ht
    exact (h1 _ (List.mem_singleton.2 rfl)).1
  | neg i =>
    rw [chk, force3_eq] at h
    obtain ⟨t, ht, h1⟩ := test_sound h hm
    obtain rfl := List.mem_singleton.1 ht
    have h2 := (h1 _ (List.mem_singleton.2 rfl)).2 rfl
    simp only [mkT] at h2
    rw [ev3_mul] at h2
    have e : ev3 [[[(-1 : Int)]]] a b z = -1 := by simp [ev3, ev2, ev1]
    rw [e] at h2
    linarith [hc i]
  | mul D ms =>
    rw [chk, Bool.and_eq_true, force3_eq] at h
    obtain ⟨h0, h⟩ := h
    have hD : (0 : ℝ) < D := posI_pos h0
    obtain ⟨t, ht, h1⟩ := test_sound h hm
    obtain rfl := List.mem_singleton.1 ht
    have h2 := (h1 _ (List.mem_cons_self ..)).1
    have h3 := mulp_le p cs D ms a b z hc fun m hm' =>
      (h1 (mkT (aff m.2) 0) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, hm', rfl⟩))).1
    exact nonneg_of_mul_nonneg_right (h2.trans h3) hD
  | sa l r hl hr =>
    rw [chk, Bool.and_eq_true] at h
    obtain ⟨⟨m1, m2⟩, m3⟩ := hm
    rw [ha] at m2
    rcases half_cases m1 m2 with h1 | h1
    · exact hl B.a0 h.1 ha hb hz ⟨by simpa only [Box.a0, ha] using h1, m3⟩
    · exact hr B.a1 h.2 ha hb hz ⟨by simpa only [Box.a1, ha] using h1, m3⟩
  | sb l r hl hr =>
    rw [chk, Bool.and_eq_true] at h
    obtain ⟨m3, ⟨m1, m2⟩, m4⟩ := hm
    rw [hb] at m2
    rcases half_cases m1 m2 with h1 | h1
    · exact hl B.b0 h.1 ha hb hz ⟨m3, by simpa only [Box.b0, hb] using h1, m4⟩
    · exact hr B.b1 h.2 ha hb hz ⟨m3, by simpa only [Box.b1, hb] using h1, m4⟩
  | sz l r hl hr =>
    rw [chk, Bool.and_eq_true] at h
    obtain ⟨m3, m4, m1, m2⟩ := hm
    rw [hz] at m2
    rcases half_cases m1 m2 with h1 | h1
    · exact hl B.z0 h.1 ha hb hz ⟨m3, m4, by simpa only [Box.z0, hz] using h1⟩
    · exact hr B.z1 h.2 ha hb hz ⟨m3, m4, by simpa only [Box.z1, hz] using h1⟩

/-! Slabs: a box tested in parts. -/

def Box.slab (B : Box) (r c : Nat) : Box := { B with u := B.u + c * r, na := r }

def SUpto (L : Lay) (ts : List (List T)) (B : Box) (r s : Nat) : Prop :=
  ∀ c < s, test L ts (B.slab r c) = true

theorem SUpto.zero {L : Lay} {ts : List (List T)} {B : Box} {r : Nat} : SUpto L ts B r 0 := by
  intro c hc; omega

theorem SUpto.step {L : Lay} {ts : List (List T)} {B : Box} {r s : Nat} (h : SUpto L ts B r s)
    {n : Nat} (hc : allN (fun c => test L ts (B.slab r (s + c))) n = true) :
    SUpto L ts B r (s + n) := by
  intro c h1
  rcases Nat.lt_or_ge c s with h2 | h2
  · exact h c h2
  · have := allN_get _ _ hc (c - s) (by omega)
    rwa [show s + (c - s) = c by omega] at this

theorem SUpto.pos {L : Lay} {ts : List (List T)} {B : Box} {r s : Nat} (h : SUpto L ts B r s)
    (hs : 0 < s) (hn : B.na = s * r) {a b z : ℝ} (hm : B.Mem a b z) : Pos ts a b z := by
  obtain ⟨⟨m1, m2⟩, m3⟩ := hm
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h1 := h 0 hs
    refine test_sound h1 ⟨⟨?_, ?_⟩, m3⟩
    · simpa [Box.slab] using m1
    · simpa [Box.slab, hn] using m2
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hx0 : 0 ≤ (B.Da * a - B.u) / r := div_nonneg (by linarith) hr'.le
  have hx1 : (B.Da * a - B.u) / r ≤ s := by
    rw [div_le_iff₀ hr']
    have : (B.na : ℝ) = s * r := by exact_mod_cast hn
    linarith
  obtain ⟨i1, i2⟩ := idx s hs hx0 hx1
  rw [le_div_iff₀ hr'] at i1
  rw [div_le_iff₀ hr'] at i2
  refine test_sound (h (min ⌊(B.Da * a - B.u) / r⌋₊ (s - 1)) (by omega)) ⟨⟨?_, ?_⟩, m3⟩
  · simp only [Box.slab]; push_cast at i1 ⊢; linarith
  · simp only [Box.slab]; push_cast at i2 ⊢; linarith

end ReducedBody.Pack
