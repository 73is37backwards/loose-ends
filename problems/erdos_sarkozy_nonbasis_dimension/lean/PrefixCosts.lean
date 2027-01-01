module

public import problems.erdos_sarkozy_nonbasis_dimension.lean.PrefixBudget
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section
namespace NonbasisDimension

noncomputable section
open Filter Topology

/-- Uniform exponentially summable covering budgets. The sparse budget
is charged once per integer block, while the dense budget is charged per n. -/
theorem eventual_prefix_costs (s : ℝ) (hs : 1/2<s) :
    ∃ q : ℝ, 0<q ∧ q<1 ∧ ∀ᶠ j : ℕ in atTop,
      ∀ n : ℕ, j^6≤n → n<(j+1)^6 →
      (sparseBudget j n:ℝ)*(2:ℝ)^(-s*((j:ℝ)^4+1)) ≤ q^(j+1) ∧
      (denseBudget j n:ℝ)*(2:ℝ)^(-s*((n:ℝ)+1)) ≤ q^(n+1) := by
  let δ : ℝ := (s-1/2)/2
  have hd : 0<δ := by dsimp [δ]; linarith
  let q : ℝ := (2:ℝ)^(-δ)
  have hq : 0<q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q<1 := by
    unfold q
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hd)
  refine ⟨q,hq,hq1,?_⟩
  filter_upwards [eventual_prefix_budgets δ hd,eventually_ge_atTop (1:ℕ)] with j hB hj n hn hn'
  obtain ⟨hSparse,hDense⟩ := hB n hn hn'
  have hjr : (1:ℝ)≤j := by exact_mod_cast hj
  have hpow : (j:ℝ)≤(j:ℝ)^4 := le_self_pow₀ hjr (by decide)
  constructor
  · calc
      _ ≤ (2:ℝ)^(δ*((j:ℝ)^4+1))*(2:ℝ)^(-s*((j:ℝ)^4+1)) :=
        mul_le_mul_of_nonneg_right hSparse (by positivity)
      _ = (2:ℝ)^((δ-s)*((j:ℝ)^4+1)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2:ℝ)^((-δ)*((j:ℝ)+1)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hδs : δ-s ≤ -δ := by dsimp [δ]; linarith
        calc
          _ ≤ (-δ)*((j:ℝ)^4+1) := mul_le_mul_of_nonneg_right hδs (by positivity)
          _ ≤ _ := mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      _ = q^(j+1) := by
        unfold q
        rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, ← Real.rpow_mul (by norm_num)]
  · calc
      _ ≤ (2:ℝ)^((1/2+δ)*((n:ℝ)+1))*(2:ℝ)^(-s*((n:ℝ)+1)) :=
        mul_le_mul_of_nonneg_right hDense (by positivity)
      _ = (2:ℝ)^((-δ)*((n:ℝ)+1)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [δ]; ring
      _ = q^(n+1) := by
        unfold q
        rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_one,← Real.rpow_mul (by norm_num)]

/-- Least integer j with n < (j+1)^6. -/
theorem exists_block_index (n : ℕ) : ∃ j : ℕ, n < (j+1)^6 := by
  refine ⟨n,lt_of_lt_of_le (Nat.lt_succ_self n) ?_⟩
  exact le_self_pow₀ (by omega : 1≤n+1) (by decide)

def blockIndex (n : ℕ) : ℕ := Nat.find (exists_block_index n)

theorem blockIndex_spec (n : ℕ) :
    (blockIndex n)^6≤n ∧ n<(blockIndex n+1)^6 := by
  refine ⟨?_,Nat.find_spec (exists_block_index n)⟩
  by_cases h : blockIndex n=0
  · simp [h]
  · have hh : blockIndex n-1 < Nat.find (exists_block_index n) := by
      change blockIndex n-1 < blockIndex n
      omega
    have hh' := Nat.find_min (exists_block_index n) hh
    have he : blockIndex n-1+1=blockIndex n := by omega
    rwa [he,not_lt] at hh'

theorem le_blockIndex_of_pow_le {j n : ℕ} (h : j^6≤n) : j≤blockIndex n := by
  by_contra! hh
  have hp := Nat.pow_le_pow_left (show blockIndex n+1≤j by omega) 6
  exact (not_lt_of_ge (hp.trans h)) (blockIndex_spec n).2

theorem blockIndex_tendsto : Tendsto blockIndex atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (j^6)] with n hn
  exact le_blockIndex_of_pow_le hn

theorem sparseLength_tendsto : Tendsto (fun n : ℕ => n^4+1) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (le_self_pow₀ hn (by decide : 4≠0)).trans (Nat.le_succ _)

theorem denseLength_tendsto : Tendsto (fun n : ℕ => n+1) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id

theorem inverse_pow_rpow (s : ℝ) (k : ℕ) :
    (((2:ℝ)^k)⁻¹)^s=(2:ℝ)^(-s*(k:ℝ)) := by
  rw [← Real.rpow_neg_eq_inv_rpow,← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
  congr 1
  ring

theorem summable_prefix_budgets (s : ℝ) (hs : 1/2<s) :
    Summable (fun n : ℕ =>
      (sparseBudget n (n^6):ℝ)*(((2:ℝ)^(n^4+1))⁻¹)^s +
      (denseBudget (blockIndex n) n:ℝ)*(((2:ℝ)^(n+1))⁻¹)^s) := by
  obtain ⟨q,hq,hq1,hE⟩ := eventual_prefix_costs s hs
  have hqsum : Summable (fun n : ℕ => q^(n+1)) := by
    have hh := summable_geometric_of_lt_one hq.le hq1
    simpa only [pow_succ] using hh.mul_right q
  refine (hqsum.add hqsum).of_norm_bounded_eventually_nat ?_
  have hB := blockIndex_tendsto.eventually hE
  filter_upwards [hE,hB] with n hn hb
  have hnp : n^6<(n+1)^6 := pow_lt_pow_left₀ (Nat.lt_succ_self n) (Nat.zero_le _) (by decide)
  have hS := (hn (n^6) le_rfl hnp).1
  have hD := (hb n (blockIndex_spec n).1 (blockIndex_spec n).2).2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp only [inverse_pow_rpow,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  exact add_le_add hS hD

end
end NonbasisDimension
