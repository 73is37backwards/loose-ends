module
public import Mathlib.Tactic
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset

/-- A selected set of edges along a path can be charged injectively to its
selected interior vertices unless all edges of the path are selected. -/
theorem path_count (I J : Finset ℕ) {L : ℕ}
    (hI:I⊆range L) (hJ:J⊆range (L+1))
    (hleft:∀ j∈J,0<j→j-1∈I) (hright:∀ j∈J,j<L→j∈I) :
    J.card≤I.card+(if J=range (L+1) then 1 else 0) := by
  classical
  by_cases hfull:J=range (L+1)
  · have hI' : I=range L := by
      apply Subset.antisymm hI
      intro j hj
      have hj' := mem_range.mp hj
      exact hright j (hfull.symm ▸ mem_range.mpr (by omega)) hj'
    rw [ite_eq_left hfull,hfull,hI',card_range,card_range]
  · have hgap : ∃ m∈range (L+1),m∉J := by
      by_contra! h
      exact hfull (Subset.antisymm hJ h)
    obtain ⟨m,hm,hmJ⟩ := hgap
    let f : ℕ→ℕ := fun j=>if j<m then j else j-1
    have hf : Set.InjOn f (↑J:Set ℕ) := by
      intro a ha b hb he
      change a∈J at ha
      change b∈J at hb
      have ham : a≠m := fun h=>hmJ (h ▸ ha)
      have hbm : b≠m := fun h=>hmJ (h ▸ hb)
      dsimp [f] at he
      split at he <;> split at he <;> omega
    have hmap : J.image f⊆I := by
      intro j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      have ham : a≠m := fun h=>hmJ (h ▸ ha)
      have hmL := mem_range.mp hm
      dsimp [f]
      split
      · exact hright a ha (by omega)
      · exact hleft a ha (by omega)
    rw [ite_eq_right hfull,add_zero,←card_image_of_injOn hf]
    exact card_le_card hmap

#print axioms path_count
end Erdos983Intermediate.Growth
