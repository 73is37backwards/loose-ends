module
public import problems.kucheriaviy_log_density.lean.DistributionDefs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset

theorem rankMass_cons {d : ℕ} (q : Fin (d+1) → ℝ) (k : ℕ) :
    rankMass q k = ∑ j ∈ range (k+1), rankMass (Fin.tail q) (k-j) * q 0 ^ j := by
  classical
  unfold rankMass
  simp_rw [sum_mul]
  rw [sum_sigma']
  refine sum_bij (fun e _ => (⟨e 0, Fin.tail e⟩ : Σ _ : ℕ, Fin d → ℕ)) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_rankLayer, Fin.sum_univ_succ] at he
    rw [mem_sigma, mem_range, mem_rankLayer]
    change e 0 < k+1 ∧ (∑ i : Fin d, e i.succ) = k - e 0
    exact ⟨by omega, by omega⟩
  · intro x hx y hy h
    have h0 := congrArg Sigma.fst h
    have ht := congrArg (fun p : Σ _ : ℕ, Fin d → ℕ => p.2) h
    change x 0 = y 0 at h0
    change Fin.tail x = Fin.tail y at ht
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht]
  · intro b hb
    rw [mem_sigma, mem_range, mem_rankLayer] at hb
    refine ⟨Fin.cons b.1 b.2, ?_, ?_⟩
    · rw [mem_rankLayer, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · simp
  · intro e he
    rw [vectorWeight, Fin.prod_univ_succ]
    unfold vectorWeight
    simp [Fin.tail, mul_comm]

theorem rankMass_zero (q : Fin 0 → ℝ) (k : ℕ) :
    rankMass q k = if k = 0 then 1 else 0 := by
  classical
  by_cases hk : k = 0
  · subst k
    have hl : rankLayer 0 0 = univ := by
      ext e
      simp [mem_rankLayer]
      exact Subsingleton.elim _ _
    simp [rankMass, hl, vectorWeight]
  · have hl : rankLayer 0 k = ∅ := by
      ext e
      simp [mem_rankLayer, Ne.symm hk]
    simp [rankMass, hl, hk]

theorem normalizer_pos {d : ℕ} (q : Fin d → ℝ) (hq : ∀ i, q i < 1) :
    0 < normalizer q := by
  unfold normalizer
  exact prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr (hq i))

theorem rankMass_nonneg {d : ℕ} (q : Fin d → ℝ) (hq : ∀ i, 0 ≤ q i) (k : ℕ) :
    0 ≤ rankMass q k := by
  unfold rankMass vectorWeight
  exact sum_nonneg fun e _ => prod_nonneg fun i _ => pow_nonneg (hq i) _

theorem hasSum_rankMass {d : ℕ} (q : Fin d → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i < 1) : HasSum (rankMass q) (normalizer q) := by
  induction d with
  | zero =>
    have he : rankMass q = fun k => if k = 0 then 1 else 0 := funext (rankMass_zero q)
    rw [he]
    simpa [normalizer] using (hasSum_ite_eq (0:ℕ) (1:ℝ))
  | succ d ih =>
    have htail := ih (Fin.tail q) (fun i => hq0 i.succ) (fun i => hq1 i.succ)
    have hhead : HasSum (fun n : ℕ => q 0 ^ n) (1-q 0)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_nonneg (hq0 0)] using hq1 0)
    have hhn : Summable (fun n : ℕ => ‖q 0 ^ n‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hq0 0) _)] using hhead.summable
    have htn : Summable (fun n : ℕ => ‖rankMass (Fin.tail q) n‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (rankMass_nonneg (Fin.tail q) (fun i => hq0 i.succ) _)] using htail.summable
    have hh := hasSum_sum_range_mul_of_summable_norm hhn htn
    rw [hhead.tsum_eq, htail.tsum_eq] at hh
    convert hh using 1
    · funext n
      simp only [rankMass_cons]
      apply sum_congr rfl
      intro j hj
      ring
    · simp [normalizer, Fin.prod_univ_succ, Fin.tail, mul_comm]

theorem normalizedRank_nonneg {d : ℕ} (q : Fin d → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i < 1) (k : ℕ) : 0 ≤ normalizedRank q k :=
  div_nonneg (rankMass_nonneg q hq0 k) (normalizer_pos q hq1).le

theorem normalizedRank_hasSum {d : ℕ} (q : Fin d → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i < 1) : HasSum (normalizedRank q) 1 := by
  have hh := (hasSum_rankMass q hq0 hq1).div_const (normalizer q)
  change HasSum (fun k => rankMass q k / normalizer q) 1
  rw [div_self (ne_of_gt (normalizer_pos q hq1))] at hh
  exact hh

theorem normalizedRank_zero (q : Fin 0 → ℝ) (k : ℕ) :
    normalizedRank q k = if k = 0 then 1 else 0 := by
  simp [normalizedRank, rankMass_zero, normalizer]

theorem normalizedRank_cons {d : ℕ} (q : Fin (d+1) → ℝ) (hq1 : ∀ i, q i < 1) (k : ℕ) :
    normalizedRank q k = conv (normalizedRank (Fin.tail q)) (geomPMF (q 0)) k := by
  have hn : normalizer (Fin.tail q) ≠ 0 :=
    ne_of_gt (normalizer_pos _ (fun i => hq1 i.succ))
  have hq : 1 - q 0 ≠ 0 := ne_of_gt (sub_pos.mpr (hq1 0))
  have heq : normalizer q = (1-q 0)⁻¹ * normalizer (Fin.tail q) := by
    simp [normalizer, Fin.prod_univ_succ, Fin.tail, mul_comm]
  unfold normalizedRank conv geomPMF
  rw [rankMass_cons, heq, sum_div]
  apply sum_congr rfl
  intro j hj
  field_simp

end
end Kucheriaviy.WeightedSperner
