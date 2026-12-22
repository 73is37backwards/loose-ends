module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic

@[expose] public section
open Filter Finset
open scoped Topology BigOperators
namespace SullivanMeanLimit

theorem div_ratio (q : ℕ) (hq : 0 < q) :
    Tendsto (fun n : ℕ => (↑(n / q) : ℝ) / n) atTop (𝓝 (1 / (q : ℝ))) := by
  have hc : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hb : Tendsto (fun n : ℕ => (1 : ℝ) / q - 1 / n) atTop (𝓝 (1 / (q : ℝ))) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ) / q) atTop (𝓝 (1 / (q : ℝ)))).sub hc)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have H := Nat.mod_add_div n q
    have M := Nat.mod_lt n hq
    have H'' : (↑(n % q) : ℝ) + (q : ℝ) * (↑(n / q) : ℝ) = n := by exact_mod_cast H
    have M' : (↑(n % q) : ℝ) < q := by exact_mod_cast M
    have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    apply (le_div_iff₀ hnr).2
    field_simp
    nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have H := Nat.mod_add_div n q
    have H'' : (↑(n % q) : ℝ) + (q : ℝ) * (↑(n / q) : ℝ) = n := by exact_mod_cast H
    have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    apply (div_le_div_iff₀ hnr hqr).2
    linarith [show (0 : ℝ) ≤ ↑(n % q) by positivity]

noncomputable def mean (f : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range (n / (i+2)), f i k

theorem mean_bound (f : ℕ → ℕ → ℝ)
    (hf : ∀ i k, 0 ≤ f i k ∧ f i k ≤ (1 : ℝ) / (i+2 : ℕ)) (n i : ℕ) :
    ‖mean f n i‖ ≤ 1 / ((i+2 : ℕ) : ℝ)^2 := by
  have hq : (0 : ℝ) < ((i+2 : ℕ) : ℝ) := by positivity
  have hn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hs : (∑ k ∈ range (n/(i+2)), f i k) ≤ (↑(n/(i+2)) : ℝ) * (1 / ((i+2 : ℕ) : ℝ)) := by
    simpa using (Finset.sum_le_sum (s := range (n/(i+2))) (fun k _ => (hf i k).2))
  have hnon : 0 ≤ mean f n i := mul_nonneg hn (sum_nonneg fun k _ => (hf i k).1)
  rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  unfold mean
  refine (mul_le_mul_of_nonneg_left hs hn).trans ?_
  have h := Nat.div_mul_le_self n (i+2)
  have hc : (↑(n/(i+2)) : ℝ) * ((i+2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  by_cases hn0 : n = 0
  · simp [hn0]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  field_simp
  nlinarith

theorem mean_tendsto (f : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (hc : ∀ i, Tendsto (f i) atTop (𝓝 (c i))) (i : ℕ) :
    Tendsto (fun n => mean f n i) atTop (𝓝 (c i / ((i+2 : ℕ) : ℝ))) := by
  have h := ((hc i).cesaro.comp (Nat.tendsto_div_const_atTop (n := i+2) (by omega)))
  have hr := div_ratio (i+2) (by omega)
  have hm := hr.mul h
  have H : Tendsto (fun n => mean f n i) atTop (𝓝 (1 / ((i+2 : ℕ) : ℝ) * c i)) := hm.congr' ?_
  · simpa [div_eq_mul_inv, mul_comm, one_div] using H
  · filter_upwards [eventually_ge_atTop (i+2)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hq : 0 < n / (i+2) := Nat.div_pos (by omega) (by omega)
    have hq' : (0 : ℝ) < (↑(n/(i+2)) : ℝ) := by exact_mod_cast hq
    unfold mean
    simp only [Function.comp_apply]
    field_simp

theorem whole_mean (f : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (hf : ∀ i k, 0 ≤ f i k ∧ f i k ≤ (1 : ℝ) / (i+2 : ℕ))
    (hc : ∀ i, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun n => ∑' i, mean f n i) atTop
      (𝓝 (∑' i, c i / ((i+2 : ℕ) : ℝ))) := by
  apply tendsto_tsum_of_dominated_convergence
    (bound := fun i : ℕ => 1 / ((i+2 : ℕ) : ℝ)^2)
  · exact (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
  · exact mean_tendsto f c hc
  · exact Eventually.of_forall (fun n i => mean_bound f hf n i)
end SullivanMeanLimit

namespace SullivanMeanLimit
theorem inner_limit (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (hc : Summable c)
    (hg : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (c i)))
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (htail : ∀ T, ∀ᶠ n in atTop, dist (f n) (∑ i ∈ range T, g n i) ≤ err T) :
    Tendsto f atTop (𝓝 (∑' i, c i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have P := (Metric.tendsto_nhds.1 hc.hasSum.tendsto_sum_nat) (ε/3) (by positivity)
  have E := (Metric.tendsto_nhds.1 herr) (ε/3) (by positivity)
  obtain ⟨T,hT,hE⟩ := (P.and E).exists
  have hSum : Tendsto (fun n => ∑ i ∈ range T, g n i) atTop
      (𝓝 (∑ i ∈ range T, c i)) := tendsto_finsetSum _ (fun i _ => hg i)
  filter_upwards [htail T, (Metric.tendsto_nhds.1 hSum) (ε/3) (by positivity)] with n hn hs
  have hEr : err T < ε/3 := by
    rw [Real.dist_eq, sub_zero] at hE
    linarith [le_abs_self (err T)]
  have h1 := dist_triangle (f n) (∑ i ∈ range T, g n i) (∑' i, c i)
  have h2 := dist_triangle (∑ i ∈ range T, g n i) (∑ i ∈ range T, c i) (∑' i, c i)
  linarith
end SullivanMeanLimit

namespace SullivanMeanLimit
noncomputable def sparse (f : ℕ → ℕ → ℝ) (i n : ℕ) : ℝ :=
  if (i+2) ∣ n then f i (n/(i+2)-1) else 0

theorem sparse_sum (f : ℕ → ℕ → ℝ) (i n : ℕ) :
    (∑ k ∈ range n, sparse f i (k+1)) = ∑ k ∈ range (n/(i+2)), f i k := by
  let q := i+2
  have hq : 0 < q := by dsimp [q]; omega
  unfold sparse
  change (∑ k ∈ range n, if q ∣ k+1 then f i ((k+1)/q-1) else 0) = ∑ k ∈ range (n/q), f i k
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => (k+1)*q-1) ?_ ?_ ?_ ?_
  · intro k hk
    have H : k+1 ≤ n/q := by simpa [mem_range, Nat.succ_le_iff] using hk
    have H' := (Nat.le_div_iff_mul_le hq).1 H
    have HP : 0 < (k+1)*q := Nat.mul_pos (by omega) hq
    have He : (k+1)*q-1+1 = (k+1)*q := by omega
    simp only [mem_filter, mem_range, He]
    exact ⟨by omega, dvd_mul_left q (k+1)⟩
  · intro a ha b hb H
    have hp : 0 < (a+1)*q := Nat.mul_pos (by omega) hq
    have hp' : 0 < (b+1)*q := Nat.mul_pos (by omega) hq
    have HH : (a+1)*q = (b+1)*q := by omega
    have h := congrArg (· / q) HH
    rw [Nat.mul_div_cancel _ hq, Nat.mul_div_cancel _ hq] at h
    omega
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    have HH := Nat.div_mul_cancel hb.2
    have Hpos : 0 < (b+1)/q := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, zero_mul] at HH
      omega
    have Hle : (b+1)/q ≤ n/q := Nat.div_le_div_right (by omega)
    refine ⟨(b+1)/q-1, mem_range.2 (by omega), ?_⟩
    rw [show (b+1)/q-1+1=(b+1)/q by omega, HH]
    omega
  · intro k hk
    have hp : 0 < (k+1)*q := Nat.mul_pos (by omega) hq
    rw [show (k+1)*q-1+1=(k+1)*q by omega, Nat.mul_div_cancel _ hq]
    simp

noncomputable def average (f : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, ∑ i ∈ range n, sparse f i (k+1)

theorem average_eq (f : ℕ → ℕ → ℝ) (n : ℕ) :
    average f n = ∑' i, mean f n i := by
  rw [tsum_eq_sum (s := range n)]
  · unfold average mean
    rw [sum_comm, mul_sum]
    congr 1
    ext i
    rw [sparse_sum]
  · intro i hi
    have h : n < i+2 := by simp only [mem_range, not_lt] at hi; omega
    simp [mean, Nat.div_eq_of_lt h]

theorem average_limit (f : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (hf : ∀ i k, 0 ≤ f i k ∧ f i k ≤ (1 : ℝ) / (i+2 : ℕ))
    (hc : ∀ i, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (average f) atTop (𝓝 (∑' i, c i / ((i+2 : ℕ) : ℝ))) := by
  exact (whole_mean f c hf hc).congr (fun n => (average_eq f n).symm)
end SullivanMeanLimit
