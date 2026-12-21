module

public import problems.oriented_weighted_triangle_saturation.lean.weight_patterns
public import problems.oriented_weighted_triangle_saturation.lean.weighted_low_linear
public import problems.oriented_weighted_triangle_saturation.lean.weighted_low_exact_of_core
public import problems.oriented_weighted_triangle_saturation.lean.weighted_low_five_part_core

/-! Literal classification for positive weighted directed triangles
with each part of size at least two, plus a disjoint directed edge. -/

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {w : Fin 3 → ℕ} {u : ℕ} {hi : Fin 3}

theorem weighted_two_low_literal_cost_canonical (hA : Oriented A) (hu : 2 ≤ u)
    (sat : WeightedTriangleLiteralSat A (twoLowWeight u)) {a b : V} (hab : a ≠ b)
    (ha : Isolated A a) (hb : Isolated A b) : (arcs A).card = 10*u^2 := by
  have hw (i : Fin 3) : 2 ≤ twoLowWeight u i := by
    unfold twoLowWeight
    split <;> omega
  obtain ⟨⟨C⟩, rules⟩ := weighted_sat_core_rules hw sat hab ha hb
  have orA : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  have pos (i : Fin 3) : 0 < twoLowWeight u i := by have := hw i; omega
  obtain ⟨B,hB,indep⟩ := C.two_low_five_part_core orA rules pos (by omega) (fun _ => rfl)
  rw [← arc_count_active A]
  exact twoLow_arcs_of_univ B hB (fun i x hx y hy => indep i x y hx hy)

/-- Exceptional two-low case, with no restriction on the high label. -/
theorem weighted_two_low_exact_all_labels
    (hu : 2 ≤ u) (shape : ∀ k, w k = if k = hi then 2*u else u)
    (n : ℕ) (ncore : 5*u ≤ n) (large : 2*(10*(u*u))+2 ≤ n) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧ WeightedTriangleLiteralSat B w ∧
      (arcs B).card = 10*(u*u)) ∧
    ∀ B : Fin n → Fin n → Prop, Oriented B → WeightedTriangleLiteralSat B w →
      10*(u*u) ≤ (arcs B).card := by
  apply weighted_two_low_exact_of_core hu shape n ncore large
  intro B hB sat a b hab ha hb
  have move : WeightedTriangleLiteralSat B w ↔ WeightedTriangleLiteralSat B (twoLowWeight u) :=
    weighted_literal_reindex_rotation shape (fun _ => rfl)
  simpa only [pow_two] using weighted_two_low_literal_cost_canonical hB hu (move.mp sat) hab ha hb

/-- The three complementary shapes all have linear saturation. -/
theorem weighted_remaining_linear (hw : ∀ i, 2 ≤ w i) (n : ℕ)
    (hn : ∑ i, w i ≤ n)
    (shape : Function.Injective w ∨ (∃ s, ∀ i, w i = s) ∨
      ∃ hi s u, u < s ∧ s ≠ 2*u ∧ ∀ k, w k = if k = hi then s else u) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧ WeightedTriangleLiteralSat B w ∧
        (arcs B).card ≤ 2*(∑ i, w i)*n) ∧
      ∀ B : Fin n → Fin n → Prop, Oriented B → WeightedTriangleLiteralSat B w →
        n ≤ 2*(arcs B).card+1 := by
  rcases shape with (inj | eq | ⟨j,s,u,lt,ne,shape⟩)
  · simpa only [Fintype.card_fin] using
      (weighted_linear_literal (V := Fin n) hw (by simpa only [Fintype.card_fin] using hn)
        (Or.inl inj))
  · simpa only [Fintype.card_fin] using
      (weighted_linear_literal (V := Fin n) hw (by simpa only [Fintype.card_fin] using hn)
        (Or.inr eq))
  · exact weighted_two_low_linear hw lt shape ne n hn

end OrientedBlowup
