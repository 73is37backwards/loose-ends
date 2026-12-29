module
public import problems.lew_compound_laplacian.lean.LewSupremum
@[expose] public section
namespace LewLower
open LewSharpOrder

theorem excessValues_nonempty (k : ℕ) : (excessValues k).Nonempty := by
  let G : SimpleGraph (Fin k) := ⊥
  exact ⟨largestMk G (le_refl k) - (Nat.card G.edgeSet : ℝ), k, G, le_refl _, rfl⟩

/-- The supremum is exactly Lew's smallest universal upper bound, for each allowed k. -/
theorem extremalExcess_isLeast (k : ℕ) (hk : 1 ≤ k) :
    IsLeast (upperBounds (excessValues k)) (extremalExcess k) := by
  have hb : BddAbove (excessValues k) :=
    ⟨25*(k:ℝ)^(4/3:ℝ),fun _ ⟨n,G,hkn,he⟩ => he ▸ lew_spectral_upper G hk hkn⟩
  exact ⟨fun _ h => le_csSup hb h, fun _ h => csSup_le (excessValues_nonempty k) h⟩
end LewLower
#print axioms LewLower.extremalExcess_isLeast
