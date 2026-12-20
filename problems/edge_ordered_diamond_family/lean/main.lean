module

public import problems.edge_ordered_diamond_family.lean.reversed_asymptotic
public import problems.edge_ordered_diamond_family.lean.linear_every

/-! The two parts of the classification of Figure 1. -/

@[expose] public section

set_option autoImplicit false

open Filter Real
open scoped Topology

namespace OrderedDiamondFamily

open EdgeOrderedDiamond (Graph edgeFinset)

/-- The nonreversed family is linear at every insertion position. -/
theorem linear_every_bracket {p : FigurePattern} (hp : p.nonreversed) (m : ℕ) :
    (∀ G : Graph (EveryVertex m), EverySemi p G → 2*(m+4)-3 ≤ (edgeFinset G).card) ∧
    (∃ G : Graph (EveryVertex m), Free p G ∧ EverySemi p G ∧
      (edgeFinset G).card ≤ 4*(m+4)+m/2) := by
  refine ⟨?_, linear_every_upper hp m⟩
  intro G hG
  have hc : Fintype.card (EveryVertex m) = m+4 := by
    simp [EveryVertex, EveryHub, Nat.add_comm]
  have hn : 2 ≤ Fintype.card (EveryVertex m) := by omega
  simpa only [hc] using linear_min_lower hp (every_to_min hG) hn

private theorem extremalOn_bracket {V : Type} [Fintype V] [DecidableEq V]
    (p : FigurePattern) (mode : InsertionMode) (avoid : Bool) (lower upper : ℕ)
    (lowerBound : ∀ G : Graph V, Admissible p mode avoid G → lower ≤ (edgeFinset G).card)
    (upperBound : ∃ G : Graph V, Admissible p mode avoid G ∧ (edgeFinset G).card ≤ upper) :
    lower ≤ extremalOn V p mode avoid ∧ extremalOn V p mode avoid ≤ upper := by
  classical
  obtain ⟨H, hH, hu⟩ := upperBound
  have hE : ∃ m : ℕ, ∃ G : Graph V, Admissible p mode avoid G ∧ (edgeFinset G).card = m :=
    ⟨_, H, hH, rfl⟩
  unfold extremalOn
  rw [dite_eq_left hE]
  obtain ⟨G, hG, hg⟩ := Nat.find_spec hE
  exact ⟨by simpa only [hg] using lowerBound G hG, (Nat.find_min' hE ⟨H, hH, rfl⟩).trans hu⟩

/-- Exact minimum-position counts for both saturation and semisaturation. -/
theorem linear_min_count {p : FigurePattern} (hp : p.nonreversed) (t : ℕ) (avoid : Bool) :
    extremalOn (LinearVertex t) p .minimum avoid = 2*(t+2)-3 := by
  obtain ⟨lo, H, hf, hs, hcard⟩ := linear_min_exact hp t
  have bound := extremalOn_bracket p .minimum avoid (2*(t+2)-3) (2*(t+2)-3)
    (fun G hG => lo G (admissible_min hG))
    ⟨H, ⟨fun _ => hf, hs⟩, hcard.le⟩
  exact Nat.le_antisymm bound.2 bound.1

/-- Finite every-position counts for both saturation and semisaturation. -/
theorem linear_every_counts {p : FigurePattern} (hp : p.nonreversed) (m : ℕ) :
    2*(m+4)-3 ≤ extremalOn (EveryVertex m) p .every false ∧
    extremalOn (EveryVertex m) p .every false ≤ extremalOn (EveryVertex m) p .every true ∧
    extremalOn (EveryVertex m) p .every true ≤ 4*(m+4)+m/2 := by
  obtain ⟨lo, H, hf, hs, hb⟩ := linear_every_bracket hp m
  have bound (avoid : Bool) := extremalOn_bracket p .every avoid (2*(m+4)-3) (4*(m+4)+m/2)
    (fun G hG => lo G hG.2) ⟨H, ⟨fun _ => hf, hs⟩, hb⟩
  have mono : extremalOn (EveryVertex m) p .every false ≤ extremalOn (EveryVertex m) p .every true := by
    classical
    have hSat : ∃ q : ℕ, ∃ G : Graph (EveryVertex m),
        Admissible p .every true G ∧ (edgeFinset G).card = q :=
      ⟨_, H, ⟨fun _ => hf, hs⟩, rfl⟩
    have hSemi : ∃ q : ℕ, ∃ G : Graph (EveryVertex m),
        Admissible p .every false G ∧ (edgeFinset G).card = q :=
      ⟨_, H, ⟨fun _ => hf, hs⟩, rfl⟩
    unfold extremalOn
    rw [dite_eq_left hSat, dite_eq_left hSemi]
    obtain ⟨G, hG, hg⟩ := Nat.find_spec hSat
    exact Nat.find_min' hSemi ⟨G, ⟨by simp, hG.2⟩, hg⟩
  exact ⟨(bound false).1, mono, (bound true).2⟩

/-- The classification concerns precisely the six central-minimum patterns. -/
theorem figure1_classification :
    (∀ (p : Pattern) (mode : InsertionMode) (avoid : Bool),
      (∀ (n : ℕ), 2 ≤ n → 16 ≤ EdgeOrderedDiamond.inverseFactorial n →
        n * (EdgeOrderedDiamond.inverseFactorial n - 12) ≤
          extremalCount (figure (matrixKind p)) mode avoid n ∧
        extremalCount (figure (matrixKind p)) mode avoid n ≤
          n * (EdgeOrderedDiamond.inverseFactorial n + 2)) ∧
      Tendsto (fun n : ℕ => (extremalCount (figure (matrixKind p)) mode avoid n : ℝ) /
        ((n : ℝ) * (log n / log (log n)))) atTop (𝓝 1)) ∧
    (∀ (p : FigurePattern), p.nonreversed → ∀ (t : ℕ) (avoid : Bool),
      extremalOn (LinearVertex t) p .minimum avoid = 2*(t+2)-3) ∧
    (∀ (p : FigurePattern), p.nonreversed → ∀ (m : ℕ),
      2*(m+4)-3 ≤ extremalOn (EveryVertex m) p .every false ∧
      extremalOn (EveryVertex m) p .every false ≤ extremalOn (EveryVertex m) p .every true ∧
      extremalOn (EveryVertex m) p .every true ≤ 4*(m+4)+m/2) := by
  exact ⟨fun p mode avoid => ⟨fun _ => reversed_extremal_bracket p mode avoid,
    reversed_diamonds_asymptotic p mode avoid⟩, fun _ hp t avoid => linear_min_count hp t avoid,
    fun _ hp m => linear_every_counts hp m⟩

end OrderedDiamondFamily

