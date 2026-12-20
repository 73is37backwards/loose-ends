module

public import problems.edge_ordered_diamond_family.lean.lift
public import problems.edge_ordered_diamond_family.lean.refined_matrix

/-! The leading asymptotic for both saturation modes of the three reversed patterns. -/

@[expose] public section

set_option autoImplicit false

open Filter Real
open scoped Topology

namespace OrderedDiamondFamily

open EdgeOrderedDiamond (Graph Vertex edgeFinset inverseFactorial inverseFactorial_lower
  inverseFactorial_upper inverseFactorial_tendsto sharp_of_factorial_bracket)

def matrixKind : Pattern → GridPattern
  | .separated => .separated
  | .alternating => .alternating
  | .nested => .nested

theorem grid_exists (p : Pattern) (k t : ℕ) (ht : t ≤ k.factorial) :
    ∃ M : Grid k t, Function.Injective M ∧
      ∀ x y, x ≠ y → ∃ i j, i ≠ j ∧ (GridOrder (matrixKind p) M x y i j ∨ GridOrder (matrixKind p) M y x i j) := by
  classical
  obtain ⟨L,hL,horder⟩ := matrices p k
  let ρ := Fintype.equivFinOfCardEq (card_row k)
  have hc : Fintype.card (Fin t) ≤ Fintype.card (Column k) := by simpa using ht
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le hc
  let M : Grid k t := fun z => L (ρ.symm z.1, σ z.2)
  refine ⟨M, ?_, ?_⟩
  · intro a b hab
    have hh := hL hab
    exact Prod.ext (ρ.symm.injective (congrArg Prod.fst hh)) (σ.injective (congrArg Prod.snd hh))
  · intro x y hxy
    obtain ⟨i,j,hij,H⟩ := horder (σ x) (σ y) (fun h => hxy (σ.injective h))
    refine ⟨ρ i,ρ j,fun h => hij (ρ.injective h), ?_⟩
    cases p <;> simpa [GridOrder, matrixKind, MatrixWitness, M] using H

inductive InsertionMode
  | minimum
  | every

def Admissible {V : Type*} [DecidableEq V] (p : FigurePattern) (mode : InsertionMode)
    (avoid : Bool) (G : Graph V) : Prop :=
  (avoid = true → Free p G) ∧
  match mode with
  | .minimum => MinSemi p G
  | .every => EverySemi p G

theorem admissible_min {V : Type*} [DecidableEq V] {p : FigurePattern}
    {mode : InsertionMode} {avoid : Bool} {G : Graph V} (h : Admissible p mode avoid G) :
    MinSemi p G := by
  cases mode
  · exact h.2
  · exact every_to_min h.2

theorem admissible_of_every_free {V : Type*} [DecidableEq V] {p : FigurePattern}
    {G : Graph V} (h : EverySemi p G) (hf : Free p G) (mode : InsertionMode) (avoid : Bool) :
    Admissible p mode avoid G := by
  refine ⟨fun _ => hf,?_⟩
  cases mode
  · exact every_to_min h
  · exact h

abbrev HostVertex (n : ℕ) := Vertex (inverseFactorial n) (n - (inverseFactorial n + 2))

noncomputable def extremalOn (V : Type) [Fintype V] [DecidableEq V]
    (p : FigurePattern) (mode : InsertionMode) (avoid : Bool) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, ∃ G : Graph V,
    Admissible p mode avoid G ∧ (edgeFinset G).card = m
  then Nat.find h else 0

/-- Least edge count on n vertices. The convention for an empty feasible set affects no limit. -/
noncomputable def extremalCount (p : FigurePattern) (mode : InsertionMode) (avoid : Bool)
    (n : ℕ) : ℕ :=
  if inverseFactorial n + 2 ≤ n then extremalOn (HostVertex n) p mode avoid
  else extremalOn (Fin n) p mode avoid

private theorem enough_vertices {n : ℕ} (hn : 2 ≤ n) (hk : 16 ≤ inverseFactorial n) :
    inverseFactorial n + 2 ≤ n := by
  let k := inverseFactorial n
  have hlo : (k-1).factorial < n := inverseFactorial_lower hn
  have hk' : 16 ≤ k := hk
  have hfact : (k-1).factorial = (k-1)*(k-2).factorial := by
    have h : k-1 = (k-2)+1 := by omega
    calc
      (k-1).factorial = ((k-2)+1).factorial := congrArg Nat.factorial h
      _ = (k-1)*(k-2).factorial := by rw [Nat.factorial_succ,← h]
  have h2 : 2 ≤ (k-2).factorial := (show 2 ≤ k-2 by omega).trans
    (Nat.self_le_factorial _)
  have he : k+2 ≤ (k-1).factorial := by
    rw [hfact]
    exact (show k+2 ≤ (k-1)*2 by omega).trans (Nat.mul_le_mul_left _ h2)
  exact he.trans hlo.le

/-- Finite bounds for all twelve reversed-pattern parameters. -/
theorem reversed_extremal_bracket (p : Pattern) (mode : InsertionMode) (avoid : Bool)
    {n : ℕ} (hn : 2 ≤ n) (hk : 16 ≤ inverseFactorial n) :
      n * (inverseFactorial n - 12) ≤ extremalCount (figure (matrixKind p)) mode avoid n ∧
        extremalCount (figure (matrixKind p)) mode avoid n ≤ n * (inverseFactorial n + 2) := by
  classical
  let k := inverseFactorial n
  let t := n - (k+2)
  have hcard : k+2+t = n := by
    dsimp [t]
    have h := enough_vertices hn hk
    omega
  have hV : Fintype.card (HostVertex n) = n := by
    change Fintype.card (Vertex k t) = n
    simpa [Vertex, EdgeOrderedDiamond.Hub, Nat.add_comm, Nat.add_left_comm] using hcard
  have hlf : (k-1).factorial < Fintype.card (HostVertex n) := by
    rw [hV]
    exact inverseFactorial_lower hn
  have hu : t ≤ k.factorial := (Nat.sub_le n _).trans (inverseFactorial_upper n)
  obtain ⟨H,hF,hH,hbound⟩ := family_upper_of_grid (matrixKind p) k t (grid_exists p k t hu)
  have hgood : Admissible (figure (matrixKind p)) mode avoid H := admissible_of_every_free hH hF mode avoid
  have hE : ∃ m : ℕ, ∃ G : Graph (HostVertex n),
      Admissible (figure (matrixKind p)) mode avoid G ∧ (edgeFinset G).card = m :=
    ⟨_,H,hgood,rfl⟩
  unfold extremalCount
  rw [ite_eq_left (enough_vertices hn hk)]
  unfold extremalOn
  rw [dite_eq_left hE]
  obtain ⟨G,hG,hg⟩ := Nat.find_spec hE
  have hLower := family_lower (figure_reversed (matrixKind p)) (admissible_min hG) k hk hlf
  rw [hV] at hLower
  rw [hcard] at hbound
  refine ⟨by simpa only [hg] using hLower,?_⟩
  rw [Nat.mul_comm n]
  exact (Nat.find_min' hE ⟨H,hgood,rfl⟩).trans hbound

theorem reversed_diamonds_asymptotic (p : Pattern) (mode : InsertionMode) (avoid : Bool) :
    Tendsto (fun n : ℕ => (extremalCount (figure (matrixKind p)) mode avoid n : ℝ) /
      ((n : ℝ) * (log n / log (log n)))) atTop (𝓝 1) := by
  apply sharp_of_factorial_bracket
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_atTop.1 inverseFactorial_tendsto 16]
    with n hn hk using reversed_extremal_bracket p mode avoid hn hk

end OrderedDiamondFamily


