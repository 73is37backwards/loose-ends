module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Four-column recursive-line boards

We use the strengthened rules of Löfberg and Qi as in Chen and Chen,
*Recursive-Line Zarankiewicz Numbers with Four Columns*, §2,
https://arxiv.org/abs/2609.11093v2. A cell contains 0 (hole), 1 (dot) or
a label at least 2. Each dot is its own edge. A label at least 2 must occur
exactly twice; there is no restriction on the geometry of the resulting pair.
-/

@[expose] public section

namespace ZarankiewiczRL

abbrev Cell (m : ℕ) := Fin m × Fin 4
abbrev Board (m : ℕ) := Cell m → ℕ
variable {m : ℕ} (d : Board m)

def corner (x y : Cell m) : Cell m := (x.1, y.2)

def Line (x y : Cell m) : Prop := x.1 = y.1 ∨ x.2 = y.2

instance (x y : Cell m) : Decidable (Line x y) := by unfold Line; infer_instance

def Pair (x y : Cell m) : Prop := 1 < d x ∧ d x = d y ∧ x ≠ y

instance (x y : Cell m) : Decidable (Pair d x y) := by unfold Pair; infer_instance

def Same (x y : Cell m) : Prop := x = y ∨ Pair d x y

instance (x y : Cell m) : Decidable (Same d x y) := by unfold Same; infer_instance

def Simple : Prop :=
  ∀ x, 1 < d x → (Finset.univ.filter fun y => d y = d x).card = 2

def C4Free : Prop :=
  ∀ (i j : Fin m) (a b : Fin 4), i ≠ j → a ≠ b →
    d (i,a) = 1 → d (i,b) = 1 → d (j,a) = 1 → d (j,b) ≠ 1

def dotCount : ℕ := (Finset.univ.filter fun x => d x = 1).card

def pairedCells : ℕ := (Finset.univ.filter fun x => 1 < d x).card

def holes : ℕ := (Finset.univ.filter fun x => d x = 0).card

def edgeCount : ℕ := dotCount d + pairedCells d / 2

def Full : Prop := ∀ x, d x ≠ 0

def Limited : Prop := ∀ e : Board m, C4Free e → dotCount e ≤ dotCount d

variable {d} {x y z : Cell m}

theorem Pair.symm (p : Pair d x y) : Pair d y x :=
  ⟨p.2.1 ▸ p.1, p.2.1.symm, Ne.symm p.2.2⟩

theorem Same.symm (p : Same d x y) : Same d y x :=
  p.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

theorem Same.trans (h : Same d x y) (k : Same d y z) : Same d x z := by
  rcases h with rfl | p
  · exact k
  rcases k with rfl | q
  · exact Or.inr p
  by_cases e : x = z
  · exact Or.inl e
  · exact Or.inr ⟨p.1, p.2.1.trans q.2.1, e⟩

theorem Pair.left (p : Pair d x y) : d x ≠ 0 := by
  have := p.1
  omega

theorem Pair.right (p : Pair d x y) : d y ≠ 0 := p.symm.left

theorem Simple.unique (s : Simple d) (p : Pair d x y) (q : Pair d x z) : y = z := by
  obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp (s x p.1)
  have f : ∀ t, d t = d x → t = a ∨ t = b := by
    intro t ht
    have h : t ∈ Finset.univ.filter (fun y => d y = d x) := by simp [ht]
    rw [e] at h
    simpa using h
  have hx := f x rfl
  have hy := f y p.2.1.symm
  have hz := f z q.2.1.symm
  have hn := p.2.2
  have hm := q.2.2
  grind

/-- Least closure of *whether* the prescribed facts are certified. The two
diagonals may have different prescribed values. Lines and holes also
cover repeated cells and are always grounded. -/
inductive Ground (d : Board m) : Cell m → Cell m → Prop where
  | line {x y : Cell m} : Line x y → Ground d x y
  | hole {x y : Cell m} : d x = 0 → Ground d x y
  | symm {x y : Cell m} : Ground d x y → Ground d y x
  | flip {x y : Cell m} : Ground d (corner x y) (corner y x) → Ground d x y
  | block {x y : Cell m} : Pair d x y → Pair d (corner x y) (corner y x) → Ground d x y
  | subst {x y z : Cell m} : Pair d x y → Ground d x y → Ground d x z → Ground d y z

def Grounded (d : Board m) : Prop := ∀ x y, Ground d x y

theorem Ground.other (h : Ground d x y) : Ground d (corner x y) (corner y x) :=
  Ground.flip h

end ZarankiewiczRL
