module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_low_witness
public import problems.oriented_weighted_triangle_saturation.lean.triangle_reindex

/-! Eventual minimum from the five-class structural assertion. -/

@[expose] public section

namespace OrientedBlowup

variable {w : Fin 3 → ℕ} {u : ℕ} {hi : Fin 3}

theorem weighted_two_low_exact_of_core
    (hu : 2 ≤ u) (shape : ∀ k, w k = if k = hi then 2*u else u)
    (n : ℕ) (ncore : 5*u ≤ n) (large : 2*(10*(u*u))+2 ≤ n)
    (core : ∀ B : Fin n → Fin n → Prop, Oriented B → WeightedTriangleLiteralSat B w →
      ∀ a b, a ≠ b → Isolated B a → Isolated B b → (arcs B).card = 10*(u*u)) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧ WeightedTriangleLiteralSat B w ∧
      (arcs B).card = 10*(u*u)) ∧
    ∀ B : Fin n → Fin n → Prop, Oriented B → WeightedTriangleLiteralSat B w →
      10*(u*u) ≤ (arcs B).card := by
  constructor
  · obtain ⟨B,hB,sat,ar⟩ := weighted_two_low_double_witness hu ncore
    have move : WeightedTriangleLiteralSat B w ↔ WeightedTriangleLiteralSat B (twoLowWeight u) :=
      weighted_literal_reindex_rotation shape (fun _ => rfl)
    exact ⟨B,hB,move.mpr sat,by simpa only [pow_two] using ar⟩
  · intro B hB sat
    by_contra fail
    have hb : 2*(arcs B).card+2 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨a,b,ab,ha,hb⟩ := two_isolates_of_large hb
    exact fail (core B hB sat a b ab ha hb).ge

end OrientedBlowup
