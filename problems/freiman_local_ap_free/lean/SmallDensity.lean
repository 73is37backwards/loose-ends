module

public import problems.freiman_local_ap_free.lean.Density
public import problems.freiman_local_ap_free.lean.Small

@[expose] public section

namespace FreimanLocal
open Finset

/-- Literal finite-cutoff upper bound for length at least three. -/
theorem density34_upper {s:ℕ} (hs:3 ≤ s) {a:ℕ→ℕ} (ha:LocalAPFree s a) (X:ℕ) :
    3*countSequence a X ≤ 2*X+6 := by
  let m:=countSequence a X
  by_cases hm:m=0
  · change 3*m≤2*X+6
    rw [hm]
    omega
  · have Hcut := (cutoff_count ha.1 X).2 (m-1) (by omega)
    let n:ℕ := (m-1)/2
    have H := two_gap_prefix hs (gapOf_valid ha) n
    have Hsub : (∑i∈range (2*n),gapOf a i)≤∑i∈range (m-1),gapOf a i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have := Finset.mem_range.mp hi
        apply Finset.mem_range.mpr
        dsimp [n] at *
        omega
      · intro i _ _
        exact Nat.zero_le _
    have He := gapOf_positions ha.1 (m-1)
    unfold positions at He
    have Hn : 3*n≤X := by omega
    change 3*m≤2*X+6
    dsimp [n] at Hn
    omega

/-- Literal finite-cutoff upper bound for length at least five. -/
theorem density58_upper {s:ℕ} (hs:5 ≤ s) {a:ℕ→ℕ} (ha:LocalAPFree s a) (X:ℕ) :
    9*countSequence a X ≤ 4*X+38 := by
  let m:=countSequence a X
  change 9*m ≤ 4*X+38
  by_cases hm:m<4
  · omega
  · have Hcut := (cutoff_count ha.1 X).2 (m-1) (by omega)
    have H := four_gap_prefix hs (gapOf_valid ha) (m-4)
    rw [show m-4+3=m-1 by omega] at H
    have He:=gapOf_positions ha.1 (m-1)
    unfold positions at He
    omega

theorem gaps34_mean : (∑i∈range 2,(gaps34 i:ℚ))=(3/2:ℚ)*2 := by rw [← Nat.cast_sum, gaps34_sum]; norm_num
theorem gaps58_mean : (∑i∈range 4,(gaps58 i:ℚ))=(9/4:ℚ)*4 := by rw [← Nat.cast_sum, gaps58_sum]; norm_num

/-- The upper bound is attained for s=3,4, with O(1) counting error. -/
theorem density34_exact {s:ℕ} (hs:3 ≤ s) (hs':s ≤ 4) :
    ∃ a:ℕ→ℕ,LocalAPFree s a ∧
      (∀ X, 2*X≤3*countSequence a X+6) ∧
      ∀ b:ℕ→ℕ,LocalAPFree s b→∀ X,3*countSequence b X≤2*X+6 := by
  let a:=positions gaps34 0
  have ha := positions_valid (gapValid_mono hs' gaps34_valid) 0
  refine ⟨a,ha,?_,fun b hb X=>density34_upper hs hb X⟩
  intro X
  have H := periodic_positions_upper gaps34_valid.1 (show 0<2 by decide)
    gaps34_periodic (show (0:ℚ)<3/2 by norm_num) gaps34_mean (countSequence a X)
  have hc : (X:ℚ)<a (countSequence a X) := by
    exact_mod_cast (cutoff_count ha.1 X).1
  dsimp [a] at hc
  have h : (2:ℚ)*(X:ℚ)≤3*(countSequence a X:ℚ)+6 := by linarith
  exact_mod_cast h

/-- The upper bound is attained for s=5,6,7,8, with O(1) counting error. -/
theorem density58_exact {s:ℕ} (hs:5 ≤ s) (hs':s ≤ 8) :
    ∃ a:ℕ→ℕ,LocalAPFree s a ∧
      (∀ X, 4*X≤9*countSequence a X+36) ∧
      ∀ b:ℕ→ℕ,LocalAPFree s b→∀ X,9*countSequence b X≤4*X+38 := by
  let a:=positions gaps58 0
  have ha := positions_valid (gapValid_mono hs' gaps58_valid) 0
  refine ⟨a,ha,?_,fun b hb X=>density58_upper hs hb X⟩
  intro X
  have H := periodic_positions_upper gaps58_valid.1 (show 0<4 by decide)
    gaps58_periodic (show (0:ℚ)<9/4 by norm_num) gaps58_mean (countSequence a X)
  have hc : (X:ℚ)<a (countSequence a X) := by
    exact_mod_cast (cutoff_count ha.1 X).1
  dsimp [a] at hc
  have h : (4:ℚ)*(X:ℚ)≤9*(countSequence a X:ℚ)+36 := by linarith
  exact_mod_cast h

#print axioms density34_exact
#print axioms density58_exact
end FreimanLocal

