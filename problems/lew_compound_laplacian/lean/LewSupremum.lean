module
public import problems.lew_compound_laplacian.lean.LowerSharpOrder
import Mathlib.Tactic
@[expose] public section
namespace LewLower
open LewSharpOrder
noncomputable section

/-- Lew's extremal value over all finite simple graphs, with vertex labels used
    only to make the exterior basis canonical. -/
def excessValues (k : ℕ) : Set ℝ :=
  {z | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hkn : k≤n),
       z = largestMk G hkn - (Nat.card G.edgeSet : ℝ)}

def extremalExcess (k : ℕ) : ℝ := sSup (excessValues k)

/-- Explicit two-sided comparison for the supremum in Problem 7.2. -/
theorem extremal_sharp_order (k : ℕ) (hk : 32 ≤ k) :
    (k:ℝ)^(4/3:ℝ)/256 ≤ extremalExcess k ∧
    extremalExcess k ≤ 25*(k:ℝ)^(4/3:ℝ) := by
  obtain ⟨hu,hl⟩ := lew_sharp_order k hk
  have hB : BddAbove (excessValues k) :=
    ⟨25*(k:ℝ)^(4/3:ℝ),fun _ ⟨n,G,hkn,he⟩ => he ▸ hu n G hkn⟩
  obtain ⟨n,G,hkn,he⟩ := hl
  have hm : largestMk G hkn - (Nat.card G.edgeSet : ℝ) ∈ excessValues k :=
    ⟨n,G,hkn,rfl⟩
  exact ⟨he.trans (le_csSup hB hm),csSup_le ⟨_,hm⟩ (fun _ ⟨n,G,hn,h⟩ => h ▸ hu n G hn)⟩

end
end LewLower
#print axioms LewLower.extremal_sharp_order
