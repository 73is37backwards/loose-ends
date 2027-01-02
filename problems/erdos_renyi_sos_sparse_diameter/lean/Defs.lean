module
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

namespace ERSGolden

open SimpleGraph
open scoped BigOperators

/-- Maximum degree at most `k`. -/
def degreeBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Prop := ∀ v, G.degree v ≤ k

/-- Diameter at most `d`, in terms of actual graph walks. -/
def diameterBound {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ u v, ∃ p : G.Walk u v, p.length ≤ d

/-- Number of unordered edges in a finite simple graph. -/
def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ := G.edgeFinset.card

noncomputable def goldenR : ℝ := (Real.sqrt 5 - 1) / 2
noncomputable def goldenConstant : ℝ := (11 + 5 * Real.sqrt 5) / 4

/-- Endpoints reachable by a walk of exactly `j` edges. -/
noncomputable def reachSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (j : ℕ) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ p : G.Walk u v, p.length = j)

@[simp] theorem mem_reachSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : ℕ} {u v : V} :
    v ∈ reachSet G j u ↔ ∃ p : G.Walk u v, p.length = j := by
  classical
  simp [reachSet]

theorem reachSet_mem_symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : ℕ} {u v : V} :
    v ∈ reachSet G j u ↔ u ∈ reachSet G j v := by
  rw [mem_reachSet, mem_reachSet]
  constructor <;> rintro ⟨p,hp⟩ <;> exact ⟨p.reverse, by simpa using hp⟩

/-- Neighbors outside the high-degree set. -/
def lowDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (v : V) : ℕ := (G.neighborFinset v \ H).card

/-- Neighbors inside the high-degree set. -/
def highDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (v : V) : ℕ := (G.neighborFinset v ∩ H).card

end ERSGolden
