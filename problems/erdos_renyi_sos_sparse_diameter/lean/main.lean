module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Finite
public import problems.erdos_renyi_sos_sparse_diameter.lean.Limit
public import problems.erdos_renyi_sos_sparse_diameter.lean.Sharp
@[expose] public section

namespace ERSGolden

open Filter
open scoped Topology

universe u

/-- Actual sequences of finite simple graphs, including varying vertex types.
The degree and diameter assumptions are deliberately upper bounds, stronger
than the exact degree and diameter assumptions of the source problem. -/
theorem graph_asymptotic_golden_bound {d : ℕ} (hd : 3≤d) {c : ℝ} (hc : 0<c)
    (V : ℕ → Type u) [∀ j, Fintype (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (k : ℕ → ℕ)
    (hdeg : ∀ j, degreeBound (G j) (k j)) (hdiam : ∀ j, diameterBound (G j) d)
    (hn : Tendsto (fun j => Fintype.card (V j)) atTop atTop)
    (hscale : Tendsto (fun j => (k j:ℝ)/(Fintype.card (V j):ℝ)^(1/((d-1:ℕ):ℝ))) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop,
      goldenConstant-ε ≤ (edgeCount (G j):ℝ)*(k j:ℝ)^(d-1)/(Fintype.card (V j):ℝ)^2 := by
  classical
  apply asymptotic_golden_bound hd hc (fun j => Fintype.card (V j)) k
    (fun j => edgeCount (G j)) hn hscale
  intro j T hT
  exact finite_golden_bound_all (G j) hd hT (hdeg j) (hdiam j)

/-- A negative answer to Erdős–Rényi–Sós (1966), Problem 3, for every fixed
integer diameter `d≥3` and every fixed positive degree-scale constant. -/
theorem erdos_renyi_sos_problem3 {d : ℕ} (hd : 3≤d) {c : ℝ} (hc : 0<c)
    (V : ℕ → Type u) [∀ j, Fintype (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (k : ℕ → ℕ)
    (hdeg : ∀ j, degreeBound (G j) (k j)) (hdiam : ∀ j, diameterBound (G j) d)
    (hn : Tendsto (fun j => Fintype.card (V j)) atTop atTop)
    (hscale : Tendsto (fun j => (k j:ℝ)/(Fintype.card (V j):ℝ)^(1/((d-1:ℕ):ℝ))) atTop (𝓝 c)) :
    ¬ Tendsto (fun j => (edgeCount (G j):ℝ)*(k j:ℝ)^(d-1)/(Fintype.card (V j):ℝ)^2)
      atTop (𝓝 1) := by
  classical
  apply no_asymptotic_one hd hc (fun j => Fintype.card (V j)) k
    (fun j => edgeCount (G j)) hn hscale
  intro j T hT
  exact finite_golden_bound_all (G j) hd hT (hdeg j) (hdiam j)

end ERSGolden
