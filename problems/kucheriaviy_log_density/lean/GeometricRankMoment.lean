module
public import problems.kucheriaviy_log_density.lean.GeometricRankNormalization
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset

def rankCost {d : ℕ} (c : Fin d → ℝ) (e : Fin d → ℕ) : ℝ :=
  ∑ i, (e i : ℝ) * c i

def rankMoment {d : ℕ} (q c : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ e ∈ rankLayer d k, vectorWeight q e * rankCost c e

def geometricMean {d : ℕ} (q c : Fin d → ℝ) : ℝ :=
  ∑ i, c i * q i / (1 - q i)

theorem rankCost_nonneg {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i) (e : Fin d → ℕ) :
    0 ≤ rankCost c e := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hc i)

theorem rankMoment_nonneg {d : ℕ} (q c : Fin d → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hc : ∀ i, 0 ≤ c i) (k : ℕ) : 0 ≤ rankMoment q c k := by
  unfold rankMoment vectorWeight
  exact sum_nonneg fun e _ => mul_nonneg (prod_nonneg fun i _ => pow_nonneg (hq i) _) (rankCost_nonneg c hc e)

theorem rankMoment_zero (q c : Fin 0 → ℝ) (k : ℕ) : rankMoment q c k = 0 := by
  simp [rankMoment,rankCost]

theorem rankMoment_cons {d : ℕ} (q c : Fin (d+1) → ℝ) (k : ℕ) :
    rankMoment q c k =
      ∑ j ∈ range (k+1), (rankMoment (Fin.tail q) (Fin.tail c) (k-j) * q 0 ^ j +
        rankMass (Fin.tail q) (k-j) * ((j:ℝ) * q 0 ^ j * c 0)) := by
  classical
  unfold rankMoment rankMass
  simp_rw [sum_mul, ← sum_add_distrib]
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
    rw [vectorWeight, Fin.prod_univ_succ, rankCost, Fin.sum_univ_succ]
    have hW : (∏ i : Fin d, q i.succ ^ e i.succ) = vectorWeight (Fin.tail q) (Fin.tail e) := rfl
    have hC : (∑ i : Fin d, (e i.succ : ℝ) * c i.succ) =
        rankCost (Fin.tail c) (Fin.tail e) := rfl
    rw [hW,hC]
    ring

theorem hasSum_rankMoment {d : ℕ} (q c : Fin d → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 1) (hc : ∀ i, 0 ≤ c i) :
    HasSum (rankMoment q c) (normalizer q * geometricMean q c) := by
  induction d with
  | zero =>
    have he : rankMoment q c = fun _ => 0 := funext (rankMoment_zero q c)
    rw [he]
    simp [geometricMean]
  | succ d ih =>
    let qt := Fin.tail q
    let ct := Fin.tail c
    have ht0 : ∀ i, 0 ≤ qt i := fun i => hq0 i.succ
    have ht1 : ∀ i, qt i < 1 := fun i => hq1 i.succ
    have hct : ∀ i, 0 ≤ ct i := fun i => hc i.succ
    have htailM := ih qt ct ht0 ht1 hct
    have htailW := hasSum_rankMass qt ht0 ht1
    have hr : ‖q 0‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (hq0 0)] using hq1 0
    have hhead : HasSum (fun n : ℕ => q 0 ^ n) (1-q 0)⁻¹ := hasSum_geometric_of_norm_lt_one hr
    have hheadM : HasSum (fun n : ℕ => (n:ℝ)*q 0 ^ n*c 0)
        (q 0/(1-q 0)^2*c 0) := HasSum.mul_right (c 0) (hasSum_coe_mul_geometric_of_norm_lt_one hr)
    have hhn : Summable (fun n : ℕ => ‖q 0 ^ n‖) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hq0 0) _)] using hhead.summable
    have hhmn : Summable (fun n : ℕ => ‖(n:ℝ)*q 0 ^ n*c 0‖) := by
      have hn (n : ℕ) : 0 ≤ (n:ℝ)*q 0 ^ n*c 0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hq0 0) _)) (hc 0)
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _)] using hheadM.summable
    have htmn : Summable (fun n : ℕ => ‖rankMoment qt ct n‖) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (rankMoment_nonneg qt ct ht0 hct _)] using htailM.summable
    have htwn : Summable (fun n : ℕ => ‖rankMass qt n‖) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (rankMass_nonneg qt ht0 _)] using htailW.summable
    have hconvM := hasSum_sum_range_mul_of_summable_norm hhn htmn
    have hconvW := hasSum_sum_range_mul_of_summable_norm hhmn htwn
    rw [hhead.tsum_eq,htailM.tsum_eq] at hconvM
    rw [hheadM.tsum_eq,htailW.tsum_eq] at hconvW
    have hh := hconvM.add hconvW
    convert hh using 1
    · funext n
      simp only [rankMoment_cons, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      change rankMoment qt ct (n-j) * q 0 ^ j +
        rankMass qt (n-j) * ((j:ℝ)*q 0 ^ j*c 0) = _
      ring
    · have hq : 1 - q 0 ≠ 0 := (sub_pos.mpr (hq1 0)).ne'
      rw [normalizer, Fin.prod_univ_succ, geometricMean, Fin.sum_univ_succ]
      have hN : (∏ i : Fin d, (1-q i.succ)⁻¹) = normalizer qt := rfl
      have hM : (∑ i : Fin d, c i.succ*q i.succ/(1-q i.succ)) = geometricMean qt ct := rfl
      rw [hN,hM]
      field_simp [hq]
      ring

end
end Kucheriaviy.WeightedSperner
