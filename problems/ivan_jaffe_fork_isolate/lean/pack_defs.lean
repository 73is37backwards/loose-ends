module

public import problems.ivan_jaffe_fork_isolate.lean.basic

/-! The finite accounting certificate for a chain. -/

@[expose] public section


namespace VHat
variable {α : Type*} [DecidableEq α]
/-- A finite accounting certificate for a chain from the atom M to D. -/
structure Pack (F : Finset (Finset α)) (L M D : Finset α) where
  rows : Finset (Finset α)
  jumps : Finset (Finset α)
  label : Finset α → α
  level : Finset α → ℕ
  rows_sub : rows ⊆ F
  jumps_sub : jumps ⊆ F
  rows_card : rows.card = (D \ M).card
  rows_inside : ∀ X ∈ rows, X ≤ D
  rows_outside : ∀ X ∈ rows, ¬ X ≤ M
  jumps_bounds : ∀ X ∈ jumps, M < X ∧ X ≤ D
  separate : ∀ X ∈ rows, X ∉ jumps
  exceptional : ∀ X ∈ rows, ¬ M ≤ X → Atom L F X ∧ label X ∈ X ∧ label X ∉ M
  levels : ∀ X ∈ rows, ¬ M ≤ X → 0 < level X ∧ level X ≤ jumps.card
  grows : ∀ X ∈ rows, ¬ M ≤ X → ∀ Y ∈ rows, ¬ M ≤ Y → label X ∈ Y →
    X = Y ∨ level X < level Y

end VHat
