module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_low_ratio

/-! The two-low branch is linear unless the high weight is twice the low one. -/

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {w : Fin 3 → ℕ} {u s : ℕ} {hi : Fin 3}

theorem weighted_two_low_linear_lower (hA : Oriented A) (hw : ∀ i, 2 ≤ w i)
    (hu : u < s) (shape : ∀ k, w k = if k = hi then s else u)
    (bad : s ≠ 2*u) (sat : WeightedTriangleLiteralSat A w) :
    Fintype.card V ≤ 2*(arcs A).card+1 := by
  by_contra hn
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  obtain ⟨⟨C⟩, rules⟩ := weighted_sat_core_rules hw sat hab ha hb
  have orA : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  have hpos : ∀ i, 0 < w i := fun i => by have := hw i; omega
  exact bad (C.two_low_forced_ratio orA rules hpos hu shape)

theorem weighted_two_low_linear (hw : ∀ i, 2 ≤ w i)
    (hu : u < s) (shape : ∀ k, w k = if k = hi then s else u)
    (bad : s ≠ 2*u) (n : ℕ) (hn : ∑ i, w i ≤ n) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧ WeightedTriangleLiteralSat B w ∧
        (arcs B).card ≤ 2*(∑ i, w i)*n) ∧
    ∀ B : Fin n → Fin n → Prop, Oriented B → WeightedTriangleLiteralSat B w →
        n ≤ 2*(arcs B).card+1 := by
  constructor
  · simpa only [Fintype.card_fin] using
      (weighted_literal_upper_at_order (V := Fin n) hw (by simpa only [Fintype.card_fin] using hn))
  · intro B hB hs
    simpa only [Fintype.card_fin] using weighted_two_low_linear_lower hB hw hu shape bad hs

end OrientedBlowup
