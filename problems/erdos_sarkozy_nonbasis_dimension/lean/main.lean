module

public import problems.erdos_sarkozy_nonbasis_dimension.lean.HausdorffUpper
public import problems.erdos_sarkozy_nonbasis_dimension.lean.PrefixFamilies
public import problems.erdos_sarkozy_nonbasis_dimension.lean.PrefixCosts
public import problems.erdos_sarkozy_nonbasis_dimension.lean.EvenLower
public import problems.erdos_sarkozy_nonbasis_dimension.lean.EncodingIdentity

@[expose] public section

namespace NonbasisDimension

open Set Filter MeasureTheory
open scoped Classical ENNReal Topology

private theorem pow_four_le_six (j : ℕ) : j^4 ≤ j^6 := by
  by_cases hj : j=0
  · simp [hj]
  · exact Nat.pow_le_pow_right (by omega) (by decide)

private theorem sparse_card_le_budget (j : ℕ) :
    (sparseFamily (j^4) (j^2)).card ≤ sparseBudget j (j^6) := by
  unfold sparseBudget
  calc
    _ ≤ (j^4+2)^(j^2) := sparseFamily_card _ _
    _ ≤ (j^6+2)^(j^2) := Nat.pow_le_pow_left (by have := pow_four_le_six j; omega) _
    _ ≤ (j^6+2)^(j^2+1) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem dense_card_le_budget (n : ℕ) :
    (denseFamily n ((blockIndex n)^4) ((blockIndex n)^2) (blockIndex n)).card ≤
      denseBudget (blockIndex n) n := by
  let j := blockIndex n
  have ht : j^4 ≤ n := (pow_four_le_six j).trans (blockIndex_spec n).1
  have h := denseFamily_card (m:=j^2) (d:=j) ht
  calc
    _ ≤ (n+2)^(j^2+(n+1)/(j+1)) * 2^(containerBudget n (j^4) (j^2) j) := h
    _ ≤ denseBudget j n := by
      unfold denseBudget denseFingerprintBudget denseContainerBudget containerBudget
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- The difficult direction: all infinite asymptotic 3-nonbases have binary image
of Hausdorff dimension at most one half. -/
theorem encodedGamma_three_dim_upper : dimH (encodedGamma 3) ≤ (1/2 : ℝ≥0∞) := by
  apply dimH_le_half_of_measures
  intro a ha
  let F (j : ℕ) := sparseFamily (j^4) (j^2)
  let G (n : ℕ) := denseFamily n ((blockIndex n)^4) ((blockIndex n)^2) (blockIndex n)
  let m (j : ℕ) := j^4+1
  let l (n : ℕ) := n+1
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    by_cases hj : j=0
    · simp [m,hj]
    · have h := le_self_pow₀ (show 1≤j by omega) (by decide : 4≠0)
      exact h.trans (Nat.le_succ _)
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have hcost : Summable (fun n => (F n).card * (((2:ℝ)^(m n))⁻¹)^a +
      (G n).card * (((2:ℝ)^(l n))⁻¹)^a) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (summable_prefix_budgets a ha)
    intro n
    have hs : ((F n).card : ℝ) ≤ sparseBudget n (n^6) := by exact_mod_cast sparse_card_le_budget n
    have hd : ((G n).card : ℝ) ≤ denseBudget (blockIndex n) n := by exact_mod_cast dense_card_le_budget n
    exact add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
      (mul_le_mul_of_nonneg_right hd (by positivity))
  refine hausdorffMeasure_two_prefix_families a (by linarith) _ m l hm hl F G ?_ hcost
  intro N x hx
  rcases hx with ⟨A,hA,rfl⟩
  have hnon := hA.2
  unfold IsAsymptoticBasis at hnon
  push Not at hnon
  obtain ⟨n,hn,hmiss⟩ := hnon (max N ((max N 1)^6))
  let j := blockIndex n
  have hN : N ≤ n := (le_max_left _ _).trans hn
  have hj : max N 1 ≤ j := le_blockIndex_of_pow_le ((le_max_right _ _).trans hn)
  have hNj : N ≤ j := (le_max_left _ _).trans hj
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have ht : j^4 ≤ n := (pow_four_le_six j).trans (blockIndex_spec n).1
  have hm0 : 1 ≤ j^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  rcases prefix_cover (t:=j^4) (m:=j^2) (d:=j) ht hm0 (by omega) hmiss with hs|hd
  · refine mem_iUnion.mpr ⟨j-N, ?_⟩
    rw [Nat.sub_add_cancel hNj]
    apply Or.inl
    refine mem_iUnion.mpr ⟨⟨finitePrefix A (j^4+1),hs⟩,mem_prefixImage ?_⟩
    intro i hi
    exact ⟨fun h => mem_prefix.mpr ⟨hi,h⟩,fun h => (mem_prefix.mp h).2⟩
  · refine mem_iUnion.mpr ⟨n-N, ?_⟩
    rw [Nat.sub_add_cancel hN]
    apply Or.inr
    refine mem_iUnion.mpr ⟨⟨finitePrefix A (n+1),hd⟩,mem_prefixImage ?_⟩
    intro i hi
    exact ⟨fun h => mem_prefix.mpr ⟨hi,h⟩,fun h => (mem_prefix.mp h).2⟩

/-- Full answer to Erdős–Sárközy (1978), Problem 4, pp. 410–411.
The family of literal binary encodings of all infinite asymptotic nonbases of
order k≥3 has Hausdorff dimension exactly one half. -/
theorem erdos_sarkozy_1978_problem4 (k : ℕ) (hk : 3≤k) :
    dimH (encodedGamma k) = (1/2 : ℝ≥0∞) := by
  apply le_antisymm
  · have hsub : encodedGamma k ⊆ encodedGamma 3 := Set.image_mono (Gamma_mono hk)
    exact (dimH_mono hsub).trans encodedGamma_three_dim_upper
  · exact encodedGamma_dim_lower k

end NonbasisDimension
