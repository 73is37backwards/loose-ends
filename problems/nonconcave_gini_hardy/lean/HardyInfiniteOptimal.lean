module

public import problems.nonconcave_gini_hardy.lean.GiniInfinite
public import problems.nonconcave_gini_hardy.lean.HardyOptimal

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Filter Set

namespace GiniHardy

/-- The converse to `infinite_of_finite` for nonnegative prefix-local means.
Append an arbitrarily small positive geometric tail to a finite prefix. -/
theorem finite_of_infinite_bound (M : (ℕ → ℝ) → ℕ → ℝ) (L : ℝ)
    (hM : ∀ (x : ℕ → ℝ), (∀ i, 0<x i) → ∀ i, 0 ≤ M x (i+1))
    (hLcl : ∀ (x y : ℕ → ℝ) (n : ℕ), (∀ i<n, x i = y i) → M x n = M y n)
    (hInfinite : ∀ (x : ℕ → ℝ), (∀ i, 0<x i) → Summable x →
      Summable (fun i => M x (i+1)) ∧ (∑' i, M x (i+1)) ≤ L*(∑' i, x i))
    (x : ℕ → ℝ) (hx : ∀ i, 0<x i) (N : ℕ) :
    (∑ i ∈ Finset.range N, M x (i+1)) ≤ L*(∑ i ∈ Finset.range N, x i) := by
  let X : ℝ := ∑ i ∈ Finset.range N, x i
  let Y : ℝ := ∑ i ∈ Finset.range N, M x (i+1)
  change Y ≤ L*X
  have hApprox (ε : ℝ) (hε : 0<ε) : Y ≤ L*(X+2*ε) := by
    let y (i : ℕ) : ℝ := if i<N then x i else ε*(1/2:ℝ)^(i-N)
    have hypos (i : ℕ) : 0<y i := by
      dsimp [y]
      split_ifs
      · exact hx i
      · positivity
    have he (i : ℕ) : y (i+N) = ε*(1/2:ℝ)^i := by
      have hnot : ¬ i+N<N := by omega
      simp [y,hnot]
    have hnorm : ‖(1/2:ℝ)‖ < 1 := by norm_num
    have hgeom : Summable (fun i : ℕ => ε*(1/2:ℝ)^i) :=
      (summable_geometric_of_norm_lt_one hnorm).mul_left ε
    have hysum : Summable y := (summable_nat_add_iff N).1 (hgeom.congr fun i => (he i).symm)
    have hTail : (∑' i, y (i+N)) = 2*ε := by
      simp_rw [he]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
      norm_num
      ring
    have hPrefixX : (∑ i ∈ Finset.range N, y i) = X := by
      unfold X
      apply Finset.sum_congr rfl
      intro i hi
      simp [y,Finset.mem_range.mp hi]
    have hTotal : (∑' i, y i) = X+2*ε := by
      rw [← hysum.sum_add_tsum_nat_add N,hTail,hPrefixX]
    have hPrefixY : (∑ i ∈ Finset.range N, M y (i+1)) = Y := by
      unfold Y
      apply Finset.sum_congr rfl
      intro i hi
      apply hLcl y x (i+1)
      intro j hj
      have hj' : j<N := by have := Finset.mem_range.mp hi; omega
      simp [y,hj']
    obtain ⟨hmS, hmBound⟩ := hInfinite y hypos hysum
    have hp := hmS.sum_le_tsum (Finset.range N) (fun i _ => hM y hypos i)
    rw [hPrefixY] at hp
    rw [hTotal] at hmBound
    exact hp.trans hmBound
  by_contra! hBad
  let ε : ℝ := (Y-L*X)/(2*(|L|+1))
  have hepos : 0<ε := by dsimp [ε]; positivity
  have heq : 2*ε*(|L|+1)=Y-L*X := by
    dsimp [ε]
    field_simp [show |L|+1≠0 by positivity]
  have hl : L < |L|+1 := by linarith [le_abs_self L]
  have hlt : 2*ε*L < 2*ε*(|L|+1) := mul_lt_mul_of_pos_left hl (by positivity)
  nlinarith only [heq,hlt,hApprox ε hepos]

/-- Gini means depend only on the prefix indicated by n. -/
theorem G_prefix_congr (u v : ℝ) (x y : ℕ → ℝ) (n : ℕ)
    (hxy : ∀ i<n, x i = y i) : G u v x n = G u v y n := by
  have hS (s : ℝ) : S s x n = S s y n := by
    unfold S
    apply Finset.sum_congr rfl
    intro i hi
    rw [hxy i (Finset.mem_range.mp hi)]
  unfold G
  rw [hS u,hS v]

/-- The least constant in the original infinite Hardy inequality, including
summability of all the means. -/
theorem optimal_infinite_hardy_constant {u v : ℝ} (hu : 0<u) (huv : u<v) :
    IsLeast {L : ℝ | ∀ (x : ℕ → ℝ), (∀ i, 0<x i) → Summable x →
      Summable (fun i => G u v x (i+1)) ∧
      (∑' i, G u v x (i+1)) ≤ L*(∑' i, x i)} (C u v) := by
  constructor
  · intro x hx hs
    exact infinite_power_bound hu huv x hx hs
  · intro L hB
    apply finite_constant_lower hu huv
    intro x hx N
    apply finite_of_infinite_bound (G u v) L
    · intro y hy i
      exact (ratio_pos (u:=u) (v:=v) (S_pos hy u (Nat.zero_lt_succ i))
        (S_pos hy v (Nat.zero_lt_succ i))).le
    · exact G_prefix_congr u v
    · exact hB
    · exact hx

end GiniHardy

