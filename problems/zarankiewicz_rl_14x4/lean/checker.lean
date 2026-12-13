module

public import problems.zarankiewicz_rl_14x4.lean.rw3

/-!
# Checking finite derivation traces

A state is a natural number. Its bits are facts on ordered pairs of cells;
lines are implicit. Each record inserts a fact, its reverse and the opposite
diagonal in both orientations. No identification is granted merely because
the two cells have the same label. The soundness proof is independent of
the source and order of the trace.
-/

@[expose] public section

namespace ZarankiewiczRL

namespace Certificate

variable {m : ℕ} {d : Board m} {x y : Cell m} {u v : ℕ}

def address (x : Cell m) : ℕ := 4 * x.1.val + x.2.val

def index (x y : Cell m) : ℕ := address x * (4*m) + address y

private theorem address_lt (x : Cell m) : address x < 4*m := by
  unfold address
  omega

private theorem address_inj {x y : Cell m} (h : address x = address y) : x = y := by
  unfold address at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem index_inj {x y z w : Cell m} (h : index x y = index z w) :
    x = z ∧ y = w := by
  have lt (p q r s : Cell m) (l : address p < address r) : index p q < index r s := by
    calc
      _ < address p * (4*m) + 4*m := Nat.add_lt_add_left (address_lt q) _
      _ = (address p + 1) * (4*m) := (Nat.succ_mul _ _).symm
      _ ≤ address r * (4*m) := Nat.mul_le_mul_right _ l
      _ ≤ index r s := Nat.le_add_right _ _
  have hx : address x = address z := by
    rcases Nat.lt_trichotomy (address x) (address z) with l | e | l
    · exact False.elim ((lt x y z w l).ne h)
    · exact e
    · exact False.elim ((lt z w x y l).ne h.symm)
  exact ⟨address_inj hx, address_inj (Nat.add_left_cancel (by
    unfold index at h
    rw [hx] at h
    exact h))⟩

def Sound (d : Board m) (v : ℕ) : Prop :=
  ∀ x y, v.testBit (index x y) = true → Ground d x y

def Known (v : ℕ) (x y : Cell m) : Prop := Line x y ∨ v.testBit (index x y) = true

instance (v : ℕ) (x y : Cell m) : Decidable (Known v x y) := by
  unfold Known; infer_instance

def mark (v : ℕ) (x y : Cell m) : ℕ := v ||| (2 ^ index x y)

def insert (v : ℕ) (x y : Cell m) : ℕ :=
  mark (mark (mark (mark v x y) y x) (corner x y) (corner y x)) (corner y x) (corner x y)

theorem Sound.zero (d : Board m) : Sound d 0 := by
  intro x y g
  simp at g

theorem Sound.known (h : Sound d v) (k : Known v x y) : Ground d x y :=
  k.elim Ground.line (h x y)

theorem Sound.mark (h : Sound d v) (g : Ground d x y) :
    Sound d (Certificate.mark v x y) := by
  intro p q eq
  simp only [Certificate.mark, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at eq
  rcases eq with a | b
  · exact h p q a
  · obtain ⟨rfl,rfl⟩ := index_inj b
    exact g

theorem Sound.insert (h : Sound d v) (g : Ground d x y) :
    Sound d (Certificate.insert v x y) :=
  (((h.mark g).mark g.symm).mark g.other).mark g.other.symm

inductive Step (m : ℕ) where
  | hole (x y : Cell m)
  | block (x y : Cell m)
  | via (x y z : Cell m)

def next (d : Board m) (v : ℕ) : Step m → Option ℕ
  | .hole x y => if d x = 0 then some (insert v x y) else none
  | .block x y =>
    if Pair d x y ∧ Pair d (corner x y) (corner y x) then some (insert v x y) else none
  | .via x y z =>
    if Pair d x y ∧ Known v x y ∧ Known v y z then some (insert v x z) else none

theorem Sound.next (h : Sound d u) {s : Step m}
    (e : Certificate.next d u s = some v) : Sound d v := by
  cases s with
  | hole x y =>
    simp only [Certificate.next] at e
    split at e
    · cases e
      exact h.insert (.hole ‹_›)
    · contradiction
  | block x y =>
    simp only [Certificate.next] at e
    split at e
    · rename_i p
      cases e
      exact h.insert (.block p.1 p.2)
    · contradiction
  | via x y z =>
    simp only [Certificate.next] at e
    split at e
    · rename_i p
      cases e
      exact h.insert (.subst p.1.symm (h.known p.2.1).symm (h.known p.2.2))
    · contradiction

def run (d : Board m) : List (Step m) → ℕ → Option ℕ
  | [], v => some v
  | s::ss, v => match next d v s with
    | none => none
    | some w => run d ss w

theorem Sound.run (h : Sound d u) {ss : List (Step m)}
    (e : Certificate.run d ss u = some v) : Sound d v := by
  induction ss generalizing u with
  | nil => cases e; exact h
  | cons s ss ih =>
    rw [Certificate.run] at e
    split at e
    · contradiction
    · rename_i a ha
      exact ih (h.next ha) e

theorem Sound.rw3 (h : Sound d v) (all : ∀ x y : Cell m, Known v x y) : RW3 d :=
  rw3_iff_grounded.mpr fun x y => h.known (all x y)

end Certificate

end ZarankiewiczRL
