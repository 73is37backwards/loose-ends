module
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Lattice.Nat
@[expose] public section

namespace ERSDiameterFour

open SimpleGraph

/-- The source convention: exactly k²+2 vertices, maximum degree exactly k,
and diameter at most four, expressed by actual bounded walks. -/
def Admissible {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  Fintype.card V = k^2+2 ∧
  (∀ v, G.degree v ≤ k) ∧
  (∃ v, G.degree v = k) ∧
  (∀ u v, ∃ p : G.Walk u v, p.length ≤ 4)

/-- Number of unordered edges, independent of a choice of decidable adjacency. -/
noncomputable def ecard {V : Type*} (G : SimpleGraph V) : ℕ := Nat.card G.edgeSet

theorem ecard_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ecard G = G.edgeFinset.card := by
  rw [ecard, Nat.card_eq_fintype_card, G.card_edgeSet]

/-- Cyclomatic number for a connected finite graph. -/
noncomputable def excess {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ecard G + 1 - Fintype.card V

/-- Edge counts of all admissible numbered graphs. -/
def edgeCounts (k : ℕ) : Set ℕ :=
  {e | ∃ G : SimpleGraph (Fin (k^2+2)), ∃ d : DecidableRel G.Adj,
    @Admissible _ _ k G d ∧ ecard G = e}

/-- The minimum-edge quantity F₄(k²+2,k) of Erdős–Rényi–Sós (1966). -/
noncomputable def F4 (k : ℕ) : ℕ := sInf (edgeCounts k)

theorem admissible_connected {V : Type*} [Fintype V] {k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : Admissible k G) : G.Connected := by
  have hc : 0 < Fintype.card V := by rw [hG.1]; omega
  have hn : Nonempty V := Fintype.card_pos_iff.mp hc
  let _ : Nonempty V := hn
  apply SimpleGraph.Connected.mk
  intro u v
  exact ⟨(hG.2.2.2 u v).choose⟩

end ERSDiameterFour
