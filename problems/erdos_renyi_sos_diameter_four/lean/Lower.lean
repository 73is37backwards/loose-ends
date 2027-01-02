module
public import problems.erdos_renyi_sos_diameter_four.lean.HubLower
public import problems.erdos_renyi_sos_diameter_four.lean.CoreData
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section

namespace ERSDiameterFour

open SimpleGraph

/-- The explicit lower estimate for every admissible finite graph, with no
hypothesis about the existence of an extremizer. -/
theorem graph_lower {V : Type*} [Fintype V] (k : ℕ) (hk : 60 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : Admissible k G) :
    (k:ℝ) ≤ (ecard G:ℝ)-(k:ℝ)^2+500*(k:ℝ)^(2/3:ℝ) := by
  classical
  by_cases he : ecard G ≤ k^2+k+3
  · obtain ⟨hmin,hrank,hE,hq,hclose,hfar⟩ := core_data G hG hk he
    have hb := hub_lower (coreGraph G) (leafParents G) k (excess G)
      hk hmin hrank hE hq hclose hfar
    have hc := (admissible_connected hG).card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, ← ecard, hG.1] at hc
    have hx : (excess G:ℝ)+1 = (ecard G:ℝ)-(k:ℝ)^2 := by
      have hxN : excess G + (k^2+2) = ecard G+1 := by
        unfold excess
        rw [hG.1]
        exact Nat.sub_add_cancel hc
      have hxR : (excess G:ℝ) + ((k:ℝ)^2+2) = (ecard G:ℝ)+1 := by
        exact_mod_cast hxN
      linarith
    linarith
  · have hh : (k:ℝ)^2+(k:ℝ)+3 ≤ (ecard G:ℝ) := by
      exact_mod_cast (le_of_lt (lt_of_not_ge he))
    have hp : (0:ℝ) ≤ 500*(k:ℝ)^(2/3:ℝ) := by positivity
    linarith

end ERSDiameterFour
