module

public import problems.reduced_body_max_area.lean.PackBits

@[expose] public section

/-! The packed test proves positivity on a box. -/

namespace ReducedBody.Pack
open Finset

theorem T.OK.flags {L : Lay} {B : Box} {q : T} (h : q.OK L B) (hw : 0 < L.w) (u : ℕ)
    (hu : u < B.u + B.na) (c g : ℕ) (hc : c < B.nb) (hg : g < B.nz)
    (hb : (q.flags L B (L.ones B) u (q.pack L B)).testBit
      (L.w * (L.sz B * L.eb) * c + (L.w * L.ez * g + (L.w - 1))) = true)
    (i j l : ℕ) (hi : i ≤ q.da) (hj : j ≤ q.db) (hl : l ≤ q.dz) :
    (q.e : ℤ) ≤ dl B q u (B.v + c) (B.t + g) i j l := by
  unfold T.flags at hb
  rw [forceLN, forceN_eq, forceN_eq] at hb
  have h1 := foldF_bit _ _ _ (fold_bit _ _ _ _ (fold_bit _ _ _ _ hb j hj) l hl) i hi
  have hj' : j < L.eb := by have := h.eb; omega
  have hl' : l < L.ez := by have := h.ez; omega
  have h2 := h.flag hw u hu i hi (c * L.eb + j) (g * L.ez + l)
    (by calc c * L.eb + j < c * L.eb + L.eb := by omega
          _ = (c + 1) * L.eb := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hc)
    (by calc g * L.ez + l < g * L.ez + L.ez := by omega
          _ = (g + 1) * L.ez := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hg)
    (by rw [← h1]; congr 1; unfold Lay.sz; ring)
  have e : dls L B q u i (c * L.eb + j) (g * L.ez + l) = dl B q u (B.v + c) (B.t + g) i j l := by
    unfold dls dl oms om bs
    rw [Nat.mul_comm c, Nat.mul_comm g, Nat.mul_add_div (by omega), Nat.mul_add_mod,
      Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj', Nat.mul_add_div (by omega), Nat.mul_add_mod,
      Nat.div_eq_of_lt hl', Nat.mod_eq_of_lt hl', add_zero, add_zero]
  rwa [e] at h2

theorem full_bit (L : Lay) (B : Box) (hw : 0 < L.w) (c g : ℕ) (hc : c < B.nb) (hg : g < B.nz) :
    (L.full B).testBit (L.w * (L.sz B * L.eb) * c + (L.w * L.ez * g + (L.w - 1))) = true := by
  unfold Lay.full
  exact rep_bit _ _ _ _ (rep_bit _ _ _ _ (by simp) g hg) c hc

theorem andT_bit (L : Lay) (B : Box) (O u r : ℕ) (t : T2) (F : ℕ)
    (h : (andT L B O u t F).testBit r = true) :
    ∀ q ∈ t, (q.1.flags L B O u q.2).testBit r = true := by
  induction t with
  | nil => simp
  | cons q s ih =>
    rw [andT, show Nat.land = HAnd.hAnd from rfl, Nat.testBit_and, Bool.and_eq_true] at h
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨h.1, ih h.2⟩

theorem orT_bit (L : Lay) (B : Box) (O F u r : ℕ) (hF : F.testBit r = true) (ts : List T2) (U : ℕ)
    (h : orT L B O F u ts U = true) (hU : U.testBit r = false) :
    ∃ t ∈ ts, ∀ q ∈ t, (q.1.flags L B O u q.2).testBit r = true := by
  induction ts generalizing U with
  | nil => simp [orT] at h
  | cons t s ih =>
    rw [orT, forceN_eq] at h
    by_cases h1 : (andT L B O u t F).testBit r = true
    · exact ⟨t, by simp, andT_bit _ _ _ _ _ _ _ h1⟩
    · have hU' : (Nat.lor U (andT L B O u t F)).testBit r = false := by
        rw [show Nat.lor = HOr.hOr from rfl, Nat.testBit_or, hU]
        simpa using h1
      split at h
      · rename_i h2
        have h3 := congrArg (fun x => x.testBit r) (Nat.eq_of_beq_eq_true h2)
        simp only [show Nat.land = HAnd.hAnd from rfl, Nat.testBit_and, hF, hU'] at h3
        simp at h3
      · obtain ⟨t', ht', h4⟩ := ih _ h hU'
        exact ⟨t', by simp [ht'], h4⟩

theorem cell_exists (D v n : ℕ) (hn : 0 < n) (a : ℝ) (h1 : (v : ℝ) ≤ D * a)
    (h2 : D * a ≤ v + n) : ∃ c < n, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = 1 ∧
      D * a = ((v + c : ℕ) : ℝ) * x + (((v + c : ℕ) : ℝ) + 1) * y := by
  have h0 : 0 ≤ D * a - v := by linarith
  rcases h2.eq_or_lt with h | h
  · refine ⟨n - 1, by omega, 0, 1, by simp, by simp, by simp, ?_⟩
    rw [h]
    have : ((v + (n - 1) : ℕ) : ℝ) + 1 = v + n := by exact_mod_cast (by omega : v + (n - 1) + 1 = v + n)
    linarith
  · have h3 := Nat.floor_le h0
    have h4 := Nat.lt_floor_add_one (D * a - v)
    refine ⟨⌊D * a - v⌋₊, (Nat.floor_lt h0).2 (by linarith),
      1 - (D * a - v - ⌊D * a - v⌋₊), D * a - v - ⌊D * a - v⌋₊, by linarith, by linarith,
      by ring, ?_⟩
    push_cast
    ring

/-- The box as a subset of the space. -/
def Box.Mem (B : Box) (a b z : ℝ) : Prop :=
  ((B.u : ℝ) ≤ B.Da * a ∧ B.Da * a ≤ B.u + B.na) ∧ ((B.v : ℝ) ≤ B.Db * b ∧ B.Db * b ≤ B.v + B.nb) ∧
    ((B.t : ℝ) ≤ B.Dz * z ∧ B.Dz * z ≤ B.t + B.nz)

def T.ok (L : Lay) (B : Box) (q : T) : Bool :=
  Nat.ble q.p.length (q.da + 1) && q.p.all (len2 · q.db q.dz) && Nat.ble q.e 1 &&
  Nat.ble (q.db + 1) L.eb && Nat.ble (q.dz + 1) L.ez &&
  Nat.ble (top B.Da B.u B.na q.da + 1) (2 ^ L.wa) &&
  Nat.ble (sz3 q.p * (top B.Da B.u B.na q.da * (top B.Db B.v B.nb q.db * top B.Dz B.t B.nz q.dz)) + 1)
    (2 ^ (L.w - 1))

theorem T.ok_OK {L : Lay} {B : Box} {q : T} (h : q.ok L B = true) : q.OK L B := by
  simp only [T.ok, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

def Box.ok (B : Box) : Bool :=
  Nat.ble 1 B.Da && Nat.ble 1 B.na && Nat.ble 1 B.Db && Nat.ble 1 B.nb && Nat.ble 1 B.Dz &&
    Nat.ble 1 B.nz

/-- The packed test. -/
def test (L : Lay) (ts : List (List T)) (B : Box) : Bool :=
  Nat.ble 1 L.w && B.ok && ts.all (fun t => t.all (T.ok L B)) && core L ts B

theorem test_sound {L : Lay} {ts : List (List T)} {B : Box} (h : test L ts B = true)
    {a b z : ℝ} (hm : B.Mem a b z) :
    ∃ t ∈ ts, ∀ q ∈ t, 0 ≤ ev3 q.p a b z ∧ (q.e = 1 → 0 < ev3 q.p a b z) := by
  simp only [test, Box.ok, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hw, ⟨⟨⟨⟨hDa, hna⟩, hDb⟩, hnb⟩, hDz⟩, hnz⟩, hok⟩, hc⟩ := h
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hm
  obtain ⟨n, hn, x0, x1, hx0, hx1, hx, ha⟩ := cell_exists _ _ _ hna _ a1 a2
  obtain ⟨c, hcb, y0, y1, hy0, hy1, hy, hb⟩ := cell_exists _ _ _ hnb _ b1 b2
  obtain ⟨g, hgz, z0, z1, hz0, hz1, hz, hzz⟩ := cell_exists _ _ _ hnz _ c1 c2
  unfold core at hc
  rw [forceN_eq, forceN_eq, forceL_eq _ forceT2_eq] at hc
  obtain ⟨t, ht, h1⟩ := orT_bit _ _ _ _ _ _ (full_bit L B hw c g hcb hgz) _ _
    (allN_get _ _ hc n hn) (Nat.zero_testBit _)
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  refine ⟨t', ht', fun q hq => ?_⟩
  have hO := T.ok_OK (hok t' ht' q hq)
  have h2 := h1 _ (List.mem_map_of_mem hq)
  exact hO.pos _ _ _ a b z x0 x1 y0 y1 z0 z1 hx hy hz hx0 hx1 hy0 hy1 hz0 hz1 ha hb hzz hDa hDb hDz
    fun i hi j hj l hl => hO.flags hw _ (by omega) c g hcb hgz h2 i j l hi hj hl

end ReducedBody.Pack
