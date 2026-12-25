module

public import problems.radnaasumberel_weighted_hull_areas.lean.Headline
public import problems.radnaasumberel_weighted_hull_areas.lean.UnorderedBridge
public import problems.radnaasumberel_weighted_hull_areas.lean.WeightedSharp
public import problems.radnaasumberel_weighted_hull_areas.lean.AllK

@[expose] public section


noncomputable section
namespace Radnaasumberel
open Set Finset

/-- Literal unordered subtriangle sum over all three vertex labels. -/
def unorderedUnitValues (n:ℕ) : Set ℝ :=
  {v | ∃ p:Fin n→P, strictSupport p ∧ labelHull p=1 ∧
      v=∑ S ∈ (Finset.univ:Finset (Fin n)).powersetCard 3, hullArea (p '' (↑S:Set (Fin n)))}

theorem unorderedUnitValues_eq (n:ℕ) : unorderedUnitValues n = strictUnitValues n := by
  ext v
  constructor
  · rintro ⟨p,hp,ha,hv⟩
    exact ⟨p,hp,ha,hv.trans (totalArea_unordered p).symm⟩
  · rintro ⟨p,hp,ha,hv⟩
    exact ⟨p,hp,ha,hv.trans (totalArea_unordered p)⟩

/-- Conjecture 1 in the original unordered-vertex-triangle convention,
with the exact balanced product, for all strict convex unit-area n-gons. -/
theorem radnaasumberel_unordered (n:ℕ) (hn:3≤n) :
    sSup (unorderedUnitValues n)=(n/3:ℕ)*((n+1)/3:ℕ)*((n+2)/3:ℕ) := by
  rw [unorderedUnitValues_eq,radnaasumberel_conjecture n hn]
  simp [balanced]

#print axioms radnaasumberel_unordered
#print axioms weightedPhi_labelled_max
#print axioms weightedPhi_strict_lub
#print axioms balancedTriangle_dominates
#print axioms all_k_strict_lub
#print axioms weighted_triangle_supremum
end Radnaasumberel
