module
public import problems.erdos_renyi_sos_diameter_four.lean.Limit
public import problems.erdos_renyi_sos_diameter_four.lean.Lower
@[expose] public section

namespace ERSDiameterFour

open Filter
open scoped Topology

/-- The matching lower estimate at k²+2 vertices. -/
theorem F4_lower (k : ℕ) (hk : 60 ≤ k) :
    (k:ℝ) ≤ (F4 k : ℝ) - (k:ℝ)^2 + 500*(k:ℝ)^(2/3:ℝ) := by
  obtain ⟨G,d,hG,he⟩ := F4_attained k (by omega)
  let _ : DecidableRel G.Adj := d
  rw [← he]
  exact graph_lower k hk G hG

/-- Problem 4 of Erdős–Rényi–Sós, 1966, p. 235: the excess over k² is asymptotic to k. -/
theorem erdos_renyi_sos_1966_problem4 :
    Tendsto (fun k : ℕ => ((F4 k : ℝ) - (k:ℝ)^2)/(k:ℝ)) atTop (𝓝 1) :=
  F4_limit_of_lower F4_lower

end ERSDiameterFour
