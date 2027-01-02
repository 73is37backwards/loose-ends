module
public import problems.erdos_sigma_exponent_irrationality.lean.Averages
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
@[expose] public section

namespace ErdosSigmaExponent
open Finset Filter Topology

private noncomputable def dyad (j : ℕ) : ℝ := (1/2:ℝ)^(j+1)

private theorem dyad_summable : Summable dyad := by
  unfold dyad
  exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem dyad_nonneg (j : ℕ) : 0 ≤ dyad j := by unfold dyad; positivity

private theorem dyad_tsum : ∑' j, dyad j = 1 := by
  unfold dyad
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

private theorem dyad_linear_summable (C : ℝ) :
    Summable (fun j : ℕ => (C+j)*dyad j) := by
  have h1 := (summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left C
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=(1/2:ℝ)) (by norm_num)
  have h := (h1.add h2).mul_right (1/2:ℝ)
  apply h.congr
  intro j
  simp [dyad, pow_succ]
  ring

private theorem small_summable_tail (f : ℕ → ℝ) (_hf : Summable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ N ≥ L, ∑' j : ℕ, f (j+N) < δ := by
  have h := tendsto_sum_nat_add f
  have hh : ∀ᶠ N in atTop, ∑' j : ℕ, f (j+N) < δ := h.eventually_lt_const hδ
  exact eventually_atTop.1 hh

private theorem weight_le_dyad {t : ℕ} (ht : 1 < t) (j : ℕ) :
    ((t:ℝ)⁻¹)^(j+1) ≤ dyad j := by
  have ht2 : (2:ℝ) ≤ t := by exact_mod_cast (show 2≤t by omega)
  unfold dyad
  rw [← inv_eq_one_div]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht2) _

/-- For sufficiently long CRT-protected initial residue classes, the weighted
AP coefficient sum is arbitrarily small compared with the number of shifts.
The exceptional large exponents are controlled by a summable linear-geometric
majorant, chosen after the progression modulus is fixed. -/
theorem weighted_ap_small (hdiv : SigmaDivisibility) {t : ℕ} (ht : 1 < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J D : ℕ, 0 < D ∧ ∀ M r : ℕ, 0 < M →
      (∀ j < J, ∀ n : ℕ, (n+1)%M=(r+j+1)%M → D*(n+1)≤expn n) →
      ∃ K : ℕ, 0 < K ∧
        (∑' j : ℕ, (∑ i ∈ range K, (coeff (r+M*i+j+1) : ℝ)) *
          ((t:ℝ)⁻¹)^(j+1)) ≤ ε*K := by
  let e := min ε 1
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  obtain ⟨J, hJ⟩ := small_summable_tail dyad dyad_summable (δ:=e/8) (by positivity)
  have hJ' := hJ J le_rfl
  obtain ⟨D, hD⟩ := exists_nat_gt (4/e)
  have hDpos : 0 < D := by
    have h : (0:ℝ) < 4/e := by positivity
    exact_mod_cast (h.trans hD)
  have hDi : (D:ℝ)⁻¹ ≤ e/4 := by
    have hD' : (0:ℝ) < D := by exact_mod_cast hDpos
    rw [← one_div]
    apply (div_le_iff₀ hD').2
    have hh := (div_lt_iff₀ he).1 hD
    nlinarith
  refine ⟨J, D, hDpos, ?_⟩
  intro M r hM hg
  let C : ℝ := r+M+2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f : ℕ → ℝ := fun j => (C+j)*dyad j
  have hf : Summable f := dyad_linear_summable C
  have hf0 : ∀ j, 0 ≤ f j := fun j => mul_nonneg (by positivity) (dyad_nonneg j)
  obtain ⟨L0, hL0⟩ := small_summable_tail f hf (δ:=e/4) (by positivity)
  let L := max J L0
  have hJL : J ≤ L := le_max_left _ _
  have hL0L : L0 ≤ L := le_max_right _ _
  have hL := hL0 L hL0L
  let d : ℕ → ℕ := fun j => if j<J then D else 1
  have hdpos : ∀ j, 0 < d j := by intro j; dsimp [d]; split <;> omega
  have hdg : ∀ j n : ℕ, (n+1)%M=(r+(j+1))%M → d j*(n+1) ≤ expn n := by
    intro j n hn
    dsimp [d]; split
    · rename_i h; exact hg j h n (by simpa [Nat.add_assoc] using hn)
    · simpa using index_le_expn n
  have hExist : ∀ j : ℕ, ∃ N : ℕ, ∀ K ≥ N,
      (∑ i ∈ range K, (coeff (r+M*i+(j+1)):ℝ)) ≤ (((d j):ℝ)⁻¹+e/4)*K := by
    intro j
    exact sum_coeff_ap_eventually hdiv hM (hdpos j) r (j+1) (hdg j) (by positivity)
  choose N hN using hExist
  let K := (∑ j ∈ range L, N j)+1
  have hK : 0 < K := by dsimp [K]; omega
  have hNK : ∀ j<L, N j ≤ K := by
    intro j hj
    have hh : N j ≤ ∑ j ∈ range L, N j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    dsimp [K]; omega
  let a : ℕ → ℝ := fun j => ∑ i ∈ range K, (coeff (r+M*i+j+1):ℝ)
  have ha0 : ∀ j, 0 ≤ a j := by intro j; dsimp [a]; positivity
  have ha_small : ∀ j<J, a j ≤ (e/2)*K := by
    intro j hj
    have h := hN j K (hNK j (hj.trans_le hJL))
    dsimp [d] at h; rw [show (if j<J then D else 1) = D by simp [hj]] at h
    have hh : ((D:ℝ)⁻¹+e/4)*(K:ℝ) ≤ (e/2)*K :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (by simpa [a, Nat.add_assoc] using h.trans hh)
  have ha_mid : ∀ j, J ≤ j → j<L → a j ≤ 2*K := by
    intro j hj hlj
    have h := hN j K (hNK j hlj)
    dsimp [d] at h; rw [show (if j<J then D else 1) = 1 by simp [not_lt.mpr hj]] at h
    have hh : (((1:ℕ):ℝ)⁻¹+e/4)*(K:ℝ) ≤ 2*K := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num; linarith
    exact (by simpa [a, Nat.add_assoc] using h.trans hh)
  have ha_crude : ∀ j, a j ≤ (C+j)*K := by
    intro j
    have hh := sum_coeff_ap_crude hM r (j+1) K
    have hh' : a j ≤ (r:ℝ)+(M:ℝ)*K+j+1 := by
      have hhr : (∑ i ∈ range K, (coeff (r+M*i+(j+1)):ℝ)) ≤ ((r+M*K+(j+1):ℕ):ℝ) := by
        exact_mod_cast hh
      push_cast at hhr
      simpa [a, add_assoc] using hhr
    have hk1 : (1:ℝ) ≤ K := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hK))
    have hr : (0:ℝ) ≤ r := by positivity
    have hj : (0:ℝ) ≤ j := by positivity
    dsimp [C]
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hk1), mul_nonneg hj (sub_nonneg.mpr hk1)]
  let W : ℕ → ℝ := fun j => a j*((t:ℝ)⁻¹)^(j+1)
  have hW0 : ∀ j, 0 ≤ W j := by intro j; dsimp [W]; exact mul_nonneg (ha0 j) (by positivity)
  have hW_crude : ∀ j, W j ≤ (K:ℝ)*f j := by
    intro j
    dsimp [W, f]
    calc
      _ ≤ ((C+j)*K)*dyad j := mul_le_mul (ha_crude j) (weight_le_dyad ht j) (by positivity) (by positivity)
      _ = _ := by ring
  have hW : Summable W := (hf.mul_left (K:ℝ)).of_nonneg_of_le hW0 hW_crude
  have hW_small : ∀ j<J, W j ≤ ((e/2)*K)*dyad j := by
    intro j hj; dsimp [W]
    exact mul_le_mul (ha_small j hj) (weight_le_dyad ht j) (by positivity) (by positivity)
  have hW_mid : ∀ j, J≤j → j<L → W j ≤ (2*K)*dyad j := by
    intro j hj hjl; dsimp [W]
    exact mul_le_mul (ha_mid j hj hjl) (weight_le_dyad ht j) (by positivity) (by positivity)
  have hFirst : ∑ j ∈ range J, W j ≤ (e/2)*K := by
    calc
      _ ≤ ∑ j ∈ range J, ((e/2)*K)*dyad j := by
        exact sum_le_sum (fun j hj => hW_small j (mem_range.mp hj))
      _ = ((e/2)*K)*(∑ j ∈ range J, dyad j) := by rw [mul_sum]
      _ ≤ ((e/2)*K)*1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← dyad_tsum]
        exact dyad_summable.sum_le_tsum _ (fun j _ => dyad_nonneg j)
      _ = _ := by ring
  have hMid : ∑ j ∈ range (L-J), W (j+J) ≤ (e/4)*K := by
    calc
      _ ≤ ∑ j ∈ range (L-J), (2*K)*dyad (j+J) := by
        apply sum_le_sum
        intro j hj; apply hW_mid
        · omega
        · have := mem_range.mp hj; omega
      _ = (2*K)*(∑ j ∈ range (L-J), dyad (j+J)) := by rw [mul_sum]
      _ ≤ (2*K)*(∑' j, dyad (j+J)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ((summable_nat_add_iff J).2 dyad_summable).sum_le_tsum _ (fun j _ => dyad_nonneg _)
      _ ≤ (2*K)*(e/8) := mul_le_mul_of_nonneg_left hJ'.le (by positivity)
      _ = _ := by ring
  have hLast : ∑' j : ℕ, W (j+L) ≤ (e/4)*K := by
    calc
      _ ≤ ∑' j : ℕ, (K:ℝ)*f (j+L) := by
        exact ((summable_nat_add_iff L).2 hW).tsum_le_tsum (fun j => hW_crude (j+L)) (((summable_nat_add_iff L).2 hf).mul_left _)
      _ = (K:ℝ)*(∑' j : ℕ, f (j+L)) := by rw [tsum_mul_left]
      _ ≤ (K:ℝ)*(e/4) := mul_le_mul_of_nonneg_left hL.le (by positivity)
      _ = _ := by ring
  have hSplit : (∑ j ∈ range L, W j) = (∑ j ∈ range J, W j) + ∑ j ∈ range (L-J), W (j+J) := by
    conv_lhs => rw [← Nat.add_sub_of_le hJL, sum_range_add]
    simp [Nat.add_comm]
  refine ⟨K, hK, ?_⟩
  change (∑' j : ℕ, W j) ≤ ε*K
  rw [← hW.sum_add_tsum_nat_add L, hSplit]
  have hEK : e*(K:ℝ) ≤ ε*K := mul_le_mul_of_nonneg_right heε (by positivity)
  linarith

end ErdosSigmaExponent
