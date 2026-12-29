module
public import Std

@[expose] public section
namespace LewLower

/-- All sufficiently large k fall between consecutive construction scales.
    This coarse window avoids reasoning about the tiny correction from the
    number of holes; unused vertices are isolated. -/
theorem scale (k : Nat) (hk : 32 ≤ k) :
    ∃ j : Nat, 1 ≤ j ∧ 4 * (2^j)^3 ≤ k ∧ k < 32 * (2^j)^3 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 256
    · exact ⟨1,by decide,hk,h⟩
    · obtain ⟨j,hj,hlo,hhi⟩ := ih (k/8) (by omega) (by omega)
      have hd : (2^(j+1))^3 = 8 * (2^j)^3 := by
        simp only [Nat.pow_succ]
        grind
      refine ⟨j+1,by omega,?_,?_⟩ <;> rw [hd] <;> omega

/-- For every target k the number of isolated vertices can make the
    particle count exactly k while keeping every original hole mode. -/
theorem choose_padding (k : Nat) (hk : 32 ≤ k) :
    ∃ j r : Nat, 1 ≤ j ∧ k + (4^j-1) = 4*(2^j)^3 + r ∧ k < 32*(2^j)^3 := by
  obtain ⟨j,hj,hlo,hhi⟩ := scale k hk
  exact ⟨j,k + (4^j-1) - 4*(2^j)^3,hj,by omega,hhi⟩

end LewLower
#print axioms LewLower.scale
#print axioms LewLower.choose_padding
