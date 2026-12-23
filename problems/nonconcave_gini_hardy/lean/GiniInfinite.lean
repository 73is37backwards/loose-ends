module
public import problems.nonconcave_gini_hardy.lean.GiniPower
public import Mathlib.Topology.Algebra.InfiniteSum.Real
set_option warningAsError true
@[expose] public section
open scoped BigOperators
open Filter

namespace GiniHardy

/-- Finite prefix Hardy inequalities imply exactly the infinite inequality for positive
summable sequences, including convergence of the series of means. -/
theorem infinite_of_finite {x m : ℕ → ℝ} {c : ℝ} (hx : ∀ i, 0≤x i)
    (hm : ∀ i, 0≤m i) (hc : 0≤c) (hs : Summable x)
    (hfinite : ∀ N, (∑ i ∈ Finset.range N, m i) ≤ c*(∑ i ∈ Finset.range N, x i)) :
    Summable m ∧ (∑' i, m i) ≤ c*(∑' i, x i) := by
  have hbound (N:ℕ) : (∑ i ∈ Finset.range N, m i)≤c*(∑' i,x i) :=
    (hfinite N).trans (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (Finset.range N) fun i _ => hx i) hc)
  have hsum : Summable m := summable_of_sum_range_le hm hbound
  exact ⟨hsum, le_of_tendsto_of_tendsto' hsum.hasSum.tendsto_sum_nat
    (hs.hasSum.tendsto_sum_nat.const_mul c) hfinite⟩

theorem infinite_power_bound {u v : ℝ} (hu : 0<u) (huv : u<v)
    (x : ℕ → ℝ) (hx : ∀ i, 0<x i) (hs : Summable x) :
    Summable (fun i => G u v x (i+1)) ∧
      (∑' i, G u v x (i+1)) ≤ C u v*(∑' i, x i) := by
  exact infinite_of_finite (fun i => (hx i).le)
    (fun i => (ratio_pos (u:=u) (v:=v) (S_pos hx u (Nat.zero_lt_succ i)) (S_pos hx v (Nat.zero_lt_succ i))).le)
    (by linarith [C_gt_one hu huv]) hs (finite_power_bound hu huv x hx)

end GiniHardy
