module

public import Mathlib.Data.Nat.Basic

/- Order and minimum invariants of the monotone-clock calendar.
   This file does not model storage, bit operations, scans, or run time. -/
@[expose] public section

namespace MomentCurveCalendar

def Leaf (w : ℕ → ℕ) (x b : ℕ) : Prop :=
  x < b ∧ x / w 0 = b / w 0

def Right (w : ℕ → ℕ) (s x b : ℕ) : Prop :=
  x / w (s+1) = b / w (s+1) ∧ x / w s < b / w s

theorem same_block_of_dvd {x b l u : ℕ} (h : l ∣ u)
    (e : x / l = b / l) : x / u = b / u := by
  obtain ⟨k, rfl⟩ := h
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e]

theorem width_dvd_of_le {w : ℕ → ℕ} (hw : ∀ s, w s ∣ w (s+1))
    {i j : ℕ} (hij : i ≤ j) : w i ∣ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.dvd_refl _
  | succ j _ ih => exact Nat.dvd_trans ih (hw j)

theorem cover_future {w : ℕ → ℕ} {top x b : ℕ} (hxb : x < b)
    (hTop : x / w top = b / w top) :
    Leaf w x b ∨ ∃ s < top, Right w s x b := by
  induction top with
  | zero => exact Or.inl ⟨hxb, hTop⟩
  | succ top ih =>
      by_cases e : x / w top = b / w top
      · rcases ih e with h | ⟨s, hs, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨s, by omega, h⟩
      · exact Or.inr ⟨top, by omega,
          ⟨hTop, Nat.lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_of_lt hxb)) e⟩⟩

theorem below_right_deeper {w : ℕ → ℕ} (hw : ∀ s, w s ∣ w (s+1))
    {s t x b c : ℕ} (hst : s < t) (hb : Right w s x b) (hc : Right w t x c) :
    b < c := by
  have e := same_block_of_dvd (width_dvd_of_le hw (by omega : s+1 ≤ t)) hb.1
  apply Nat.lt_of_div_lt_div (c := w t)
  exact e.symm ▸ hc.2

theorem below_right_leaf {w : ℕ → ℕ} (hw : ∀ s, w s ∣ w (s+1))
    {s x b c : ℕ} (hb : Leaf w x b) (hc : Right w s x c) : b < c := by
  have e := same_block_of_dvd (width_dvd_of_le hw (Nat.zero_le s)) hb.2
  apply Nat.lt_of_div_lt_div (c := w s)
  exact e.symm ▸ hc.2

theorem right_future {w : ℕ → ℕ} {s x b : ℕ} (hb : Right w s x b) : x < b :=
  Nat.lt_of_div_lt_div hb.2

theorem right_level_unique {w : ℕ → ℕ} (hw : ∀ s, w s ∣ w (s+1))
    {s t x b : ℕ} (hb : Right w s x b) (hc : Right w t x b) : s = t := by
  rcases Nat.lt_trichotomy s t with h | h | h
  · exact False.elim (Nat.lt_irrefl _ (below_right_deeper hw h hb hc))
  · exact h
  · exact False.elim (Nat.lt_irrefl _ (below_right_deeper hw h hc hb))

theorem leaf_not_right {w : ℕ → ℕ} (hw : ∀ s, w s ∣ w (s+1))
    {s x b : ℕ} (hL : Leaf w x b) : ¬ Right w s x b := by
  intro hR
  exact Nat.lt_irrefl _ (below_right_leaf hw hL hR)

theorem right_same_child {w : ℕ → ℕ} {s x y b : ℕ} (h : w s ∣ w (s+1))
    (e : x / w s = y / w s) : Right w s x b ↔ Right w s y b := by
  have p := same_block_of_dvd h e
  unfold Right
  rw [e, p]

theorem right_tick_subset {w : ℕ → ℕ} {s x y b : ℕ} (hxy : x ≤ y)
    (hp : x / w (s+1) = y / w (s+1)) (h : Right w s y b) :
    Right w s x b :=
  ⟨hp.trans h.1, Nat.lt_of_le_of_lt (Nat.div_le_div_right hxy) h.2⟩

def MinOf (P : ℕ → Prop) : Option ℕ → Prop
  | none => ∀ b, ¬ P b
  | some a => P a ∧ ∀ b, P b → a ≤ b

def insertMin (b : ℕ) : Option ℕ → Option ℕ
  | none => some b
  | some a => some (min a b)

theorem minOf_mono_some {P Q : ℕ → Prop} {a : ℕ}
    (h : MinOf P (some a)) (hsub : ∀ b, Q b → P b) (ha : Q a) :
    MinOf Q (some a) :=
  ⟨ha, fun b hb => h.2 b (hsub b hb)⟩

theorem min_insert {P : ℕ → Prop} {a : Option ℕ} (b : ℕ) (h : MinOf P a) :
    MinOf (fun i => P i ∨ i = b) (insertMin b a) := by
  cases a with
  | none =>
      refine ⟨Or.inr rfl, ?_⟩
      intro i hi
      rcases hi with hi | rfl
      · exact False.elim (h i hi)
      · exact Nat.le_refl _
  | some a =>
      refine ⟨?_, ?_⟩
      · by_cases hh : a ≤ b
        · simp only [min_eq_left hh]
          exact Or.inl h.1
        · simp only [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hh))]
          exact Or.inr trivial
      · intro i hi
        rcases hi with hi | rfl
        · exact Nat.le_trans (min_le_left _ _) (h.2 i hi)
        · exact min_le_right _ _

theorem minOf_congr {P Q : ℕ → Prop} {a : Option ℕ}
    (he : ∀ b, P b ↔ Q b) : MinOf P a ↔ MinOf Q a := by
  cases a <;> simp only [MinOf, he]

theorem update_min_right {w : ℕ → ℕ} {H : ℕ → Prop} {s x k : ℕ}
    {a : Option ℕ} (h : MinOf (fun b => H b ∧ Right w s x b) a)
    (hk : Right w s x k) :
    MinOf (fun b => (H b ∨ b = k) ∧ Right w s x b) (insertMin k a) := by
  apply (minOf_congr (fun b => ?_)).mp (min_insert k h)
  constructor
  · rintro (⟨hH, hR⟩ | rfl)
    · exact ⟨Or.inl hH, hR⟩
    · exact ⟨Or.inr rfl, hk⟩
  · rintro ⟨hH | rfl, hR⟩
    · exact Or.inl ⟨hH, hR⟩
    · exact Or.inr rfl

theorem preserve_min_right_of_other_bucket {w : ℕ → ℕ} {H : ℕ → Prop}
    {s x k : ℕ} {a : Option ℕ}
    (h : MinOf (fun b => H b ∧ Right w s x b) a) (hk : ¬Right w s x k) :
    MinOf (fun b => (H b ∨ b = k) ∧ Right w s x b) a := by
  apply (minOf_congr (fun b => ?_)).mp h
  constructor
  · exact fun ⟨hH, hR⟩ => ⟨Or.inl hH, hR⟩
  · rintro ⟨hH | rfl, hR⟩
    · exact ⟨hH, hR⟩
    · exact False.elim (hk hR)

theorem preserve_min_right_tick {w : ℕ → ℕ} {H : ℕ → Prop} {s x y k : ℕ}
    (hxy : x ≤ y) (hp : x / w (s+1) = y / w (s+1))
    (h : MinOf (fun b => H b ∧ Right w s x b) (some k))
    (hk : Right w s y k) :
    MinOf (fun b => H b ∧ Right w s y b) (some k) := by
  exact minOf_mono_some h
    (fun _ hb => ⟨hb.1, right_tick_subset hxy hp hb.2⟩) ⟨h.1.1, hk⟩

theorem cached_leaf_gives_global_min {w : ℕ → ℕ} {H : ℕ → Prop} {top x k : ℕ}
    (hw : ∀ s, w s ∣ w (s+1))
    (hTop : ∀ b, H b → x < b → x / w top = b / w top)
    (hL : MinOf (fun b => H b ∧ Leaf w x b) (some k)) :
    MinOf (fun b => H b ∧ x < b) (some k) := by
  refine ⟨⟨hL.1.1, hL.1.2.1⟩, ?_⟩
  intro b hb
  rcases cover_future hb.2 (hTop b hb.1 hb.2) with h | ⟨s, _, h⟩
  · exact hL.2 b ⟨hb.1, h⟩
  · exact Nat.le_of_lt (below_right_leaf hw hL.1.2 h)

theorem deepest_cache_gives_global_min {w : ℕ → ℕ} {H : ℕ → Prop}
    {top s x k : ℕ} (hw : ∀ s, w s ∣ w (s+1))
    (hTop : ∀ b, H b → x < b → x / w top = b / w top)
    (hL : MinOf (fun b => H b ∧ Leaf w x b) none)
    (hR : ∀ t < s, MinOf (fun b => H b ∧ Right w t x b) none)
    (h : MinOf (fun b => H b ∧ Right w s x b) (some k)) :
    MinOf (fun b => H b ∧ x < b) (some k) := by
  refine ⟨⟨h.1.1, right_future h.1.2⟩, ?_⟩
  intro b hb
  rcases cover_future hb.2 (hTop b hb.1 hb.2) with hB | ⟨t, _, hB⟩
  · exact False.elim (hL b ⟨hb.1, hB⟩)
  · rcases Nat.lt_trichotomy t s with hlt | rfl | hgt
    · exact False.elim (hR t hlt b ⟨hb.1, hB⟩)
    · exact h.2 b ⟨hb.1, hB⟩
    · exact Nat.le_of_lt (below_right_deeper hw hgt h.1.2 hB)

theorem all_caches_empty {w : ℕ → ℕ} {H : ℕ → Prop} {top x : ℕ}
    (hTop : ∀ b, H b → x < b → x / w top = b / w top)
    (hL : MinOf (fun b => H b ∧ Leaf w x b) none)
    (hR : ∀ t < top, MinOf (fun b => H b ∧ Right w t x b) none) :
    MinOf (fun b => H b ∧ x < b) none := by
  intro b hb
  rcases cover_future hb.2 (hTop b hb.1 hb.2) with hB | ⟨t, ht, hB⟩
  · exact hL b ⟨hb.1, hB⟩
  · exact hR t ht b ⟨hb.1, hB⟩


/-- A one-tick advance cannot cross two children of the same (positive) width. -/
theorem child_step {q x : ℕ} (hq : 0 < q) :
    (x+1) / q ≤ x / q + 1 := by
  have hx : x < (x / q + 1) * q :=
    (Nat.div_lt_iff_lt_mul hq).mp (by omega)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hq).mpr
  change x + 1 < ((x / q + 1) + 1) * q
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- At the common parent a cached key expires precisely on entering its child. -/
theorem old_right_survives_iff {w : ℕ → ℕ} {s x b : ℕ} (hw : 0 < w s)
    (hp : x / w (s+1) = (x+1) / w (s+1)) (h : Right w s x b) :
    Right w s (x+1) b ↔ (x+1) / w s ≠ b / w s := by
  have hstep := child_step (x := x) hw
  have hlt := h.2
  constructor
  · intro hn
    exact Nat.ne_of_lt hn.2
  · intro hn
    refine ⟨hp.symm.trans h.1, ?_⟩
    omega


/-- Scanning the first occupied future child and finding its minimum is sufficient. -/
theorem first_occupied_child_min {P : ℕ → Prop} {q i k : ℕ}
    (hk : k / q = i)
    (hfirst : ∀ b, P b → i ≤ b / q)
    (hloc : MinOf (fun b => P b ∧ b / q = i) (some k)) :
    MinOf P (some k) := by
  refine ⟨hloc.1.1, ?_⟩
  intro b hb
  by_cases he : b / q = i
  · exact hloc.2 b ⟨hb, he⟩
  · have hi : i < b / q := Nat.lt_of_le_of_ne (hfirst b hb) (Ne.symm he)
    rw [← hk] at hi
    exact Nat.le_of_lt (Nat.lt_of_div_lt_div hi)

end MomentCurveCalendar
