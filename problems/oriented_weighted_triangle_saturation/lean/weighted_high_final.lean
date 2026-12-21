module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_components
public import problems.oriented_weighted_triangle_saturation.lean.weighted_high_results
public import problems.oriented_weighted_triangle_saturation.lean.weighted_high_witness
public import problems.oriented_weighted_triangle_saturation.lean.triangle_reindex

/-! No small-core hypothesis remains for the two-high weighted branch. -/

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {w : Fin 3 → ℕ} {s u : ℕ} {lo : Fin 3}

def twoHighConst (s u : ℕ) : ℕ := if s = u+1 then (3*s).choose 2 else 3*(s*s)

theorem two_high_literal_costs (hA : Oriented A) (hw : ∀ i, 2 ≤ w i)
    (hu : u < s) (shape : ∀ k, w k = if k = lo then u else s)
    (sat : WeightedTriangleLiteralSat A w) {a b : V} (hab : a ≠ b)
    (ha : Isolated A a) (hb : Isolated A b) : (arcs A).card = twoHighConst s u := by
  classical
  obtain ⟨⟨C⟩, rules⟩ := weighted_sat_core_rules hw sat hab ha hb
  have no : ∀ x : Active A, ¬ activeArc A x x := fun x => hA.1 x.1
  have max : ∀ k, w k ≤ s := fun k => by rw [shape]; split <;> omega
  have large : 2*s ≤ ∑ k, w k := by rw [two_high_sum shape]; omega
  have positive : 0 < w lo := by have := hw lo; omega
  have small := weighted_missing_residue_lt C rules max no large positive
    (by rw [shape lo, ite_eq_left rfl]; exact hu)
  rw [Finset.card_compl,C.carrier_size,two_high_sum shape] at small
  have h := two_high_literal_costs_of_small_residue hA hw hu shape sat hab ha hb small
  unfold twoHighConst
  split
  · rename_i e
    exact h.2 e
  · rename_i e
    exact h.1 (by omega)

theorem two_high_literal_eventual_lower (hA : Oriented A) (hw : ∀ i, 2 ≤ w i)
    (hu : u < s) (shape : ∀ k, w k = if k = lo then u else s)
    (sat : WeightedTriangleLiteralSat A w)
    (large : 2*twoHighConst s u+2 ≤ Fintype.card V) :
    twoHighConst s u ≤ (arcs A).card := by
  by_contra fail
  have hsmall : 2*(arcs A).card+2 ≤ Fintype.card V := by omega
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large hsmall
  exact fail (two_high_literal_costs hA hw hu shape sat hab ha hb).ge


/-- The two-high formula with smallest part labelled 2; reindexing cyclic
labels gives the other presentations of the same weighted triangle. -/
theorem weighted_two_high_exact (hu : 2 ≤ u) (lt : u < s)
    (n : ℕ) (ncore : 3*s ≤ n) (large : 2*twoHighConst s u+2 ≤ n) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧
      WeightedTriangleLiteralSat B (twoHighWeight s u) ∧ (arcs B).card = twoHighConst s u) ∧
    (∀ B : Fin n → Fin n → Prop, Oriented B →
      WeightedTriangleLiteralSat B (twoHighWeight s u) → twoHighConst s u ≤ (arcs B).card) := by
  constructor
  · by_cases eq : s = u+1
    · simpa only [twoHighConst,ite_eq_left eq] using
        (weighted_two_high_tournament_witness hu eq.symm ncore)
    · simpa only [twoHighConst,ite_eq_right eq,pow_two] using
        (weighted_two_high_independent_witness hu (show u+2≤s by omega) ncore)
  · intro B hB sat
    exact two_high_literal_eventual_lower hB (fun i => by
      split <;> omega) lt (fun _ => rfl) sat (by simpa using large)

theorem weighted_two_high_exact_all_labels (hu : 2 ≤ u) (lt : u < s)
    (shape : ∀ i, w i = if i = lo then u else s)
    (n : ℕ) (ncore : 3*s ≤ n) (large : 2*twoHighConst s u+2 ≤ n) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧
      WeightedTriangleLiteralSat B w ∧ (arcs B).card = twoHighConst s u) ∧
    (∀ B : Fin n → Fin n → Prop, Oriented B →
      WeightedTriangleLiteralSat B w → twoHighConst s u ≤ (arcs B).card) := by
  have move (B : Fin n → Fin n → Prop) :
      WeightedTriangleLiteralSat B w ↔ WeightedTriangleLiteralSat B (twoHighWeight s u) :=
    weighted_literal_reindex_rotation shape (fun _ => rfl)
  obtain ⟨⟨B,hB,sat,hc⟩,hmin⟩ := weighted_two_high_exact hu lt n ncore large
  exact ⟨⟨B,hB,(move B).mpr sat,hc⟩,fun D hD hsat => hmin D hD ((move D).mp hsat)⟩

end OrientedBlowup
