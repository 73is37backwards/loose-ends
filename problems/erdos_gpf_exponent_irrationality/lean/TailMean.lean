module

public import problems.erdos_gpf_exponent_irrationality.lean.Series

@[expose] public section

namespace ErdosGPF

open Finset Filter
open scoped Topology

/-- Prefix bound for coefficients in an arithmetic progression, without
assuming any asymptotic distribution. -/
theorem sum_coeff_progression_le (M s N : ℕ) (hM : 0 < M) :
    ∑ i ∈ range N, coeff (M*i+s) ≤ M*N+s := by
  let S := (range N).image (fun i => M*i+s)
  have hinj : Function.Injective (fun i : ℕ => M*i+s) := by
    intro a b hab
    change M*a+s=M*b+s at hab
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  have hS : ∀ k ∈ S, k ≤ M*N+s := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have := Nat.mul_le_mul_left M (Nat.le_of_lt (mem_range.mp hi))
    omega
  calc
    _ = ∑ k ∈ S, coeff k := by
      unfold S
      rw [sum_image hinj.injOn]
    _ = ((range (M*N+s)).filter (fun n => expn n ∈ S)).card := sum_coeff_fiber S _ hS
    _ ≤ _ := (card_filter_le _ _).trans_eq (card_range _)

/-- Arithmetic-progression average of a nonnegative coefficient sequence is
uniformly dominated by a summable linear-geometric majorant after weighting.
Consequently termwise AP mean 1 implies mean normalized tail 1/(t−1). -/
theorem tailMean_of_coeffMean (t M s : ℕ) (ht : 1 < t) (hM : 0 < M)
    (hmean : ∀ r : ℕ, Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, (coeff (M*i+r):ℝ))/(N:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, tail t (M*i+s))/(N:ℝ))
      atTop (𝓝 (1/((t:ℝ)-1))) := by
  let q := (t:ℝ)⁻¹
  have hq : 0 < q := inv_base_pos ht
  have hq1 : q < 1 := inv_base_lt_one ht
  have hg : Summable (fun j : ℕ => q^j) := summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_pos hq])
  have hg1 : Summable (fun j : ℕ => q^(j+1)) := by
    simpa [pow_succ] using hg.mul_right q
  have hjg : Summable (fun j : ℕ => (j:ℝ)*q^(j+1)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖q‖<1 by rwa [Real.norm_eq_abs,abs_of_pos hq])
    simpa [pow_one,pow_succ,mul_assoc] using h.mul_right q
  let C : ℝ := M+s+1
  let f := fun (N j : ℕ) =>
    ((∑ i ∈ range N, (coeff (M*i+s+j+1):ℝ))/(N:ℝ))*q^(j+1)
  have hsum : Summable (fun j : ℕ => (C+j)*q^(j+1)) := by
    simpa [add_mul] using (hg1.mul_left C).add hjg
  have hpoint : ∀ j : ℕ, Tendsto (fun N => f N j) atTop (𝓝 (q^(j+1))) := by
    intro j
    have H := (hmean (s+j+1)).mul_const (q^(j+1))
    simpa [f, Nat.add_assoc, one_mul] using H
  have hdom : ∀ᶠ N in (atTop : Filter ℕ), ∀ j, ‖f N j‖ ≤ (C+j)*q^(j+1) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN j
    have hNr : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    have hb := sum_coeff_progression_le M (s+j+1) N hM
    have hb' : (∑ i ∈ range N, (coeff (M*i+s+j+1):ℝ)) ≤ (M:ℝ)*N+s+j+1 := by
      exact_mod_cast (by simpa [Nat.add_assoc] using hb)
    have hn : (1:ℝ)≤N := by exact_mod_cast hN
    have H : (∑ i ∈ range N, (coeff (M*i+s+j+1):ℝ))/(N:ℝ) ≤ C+j := by
      apply (div_le_iff₀ hNr).2
      dsimp [C]
      calc
        _ ≤ (M:ℝ)*N+s+j+1 := hb'
        _ ≤ (M+s+1+j)*N := by
          have hm := mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ (s:ℝ)+1+j by positivity)
          nlinarith
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f]; positivity)]
    exact mul_le_mul_of_nonneg_right H (pow_nonneg hq.le _)
  have hT := tendsto_tsum_of_dominated_convergence hsum hpoint hdom
  have hlimit : ∑' j : ℕ, q^(j+1) = 1/((t:ℝ)-1) := by
    simp_rw [pow_succ]
    rw [hg.tsum_mul_right,tsum_geometric_of_lt_one hq.le hq1]
    dsimp [q]
    have ht' : (1:ℝ)<t := by exact_mod_cast ht
    field_simp
  rw [hlimit] at hT
  convert hT using 2
  rename_i N
  unfold f tail
  rw [← Summable.tsum_finsetSum (fun i _ => summable_tail ht (M*i+s))]
  rw [← tsum_div_const]
  apply tsum_congr
  intro j
  rw [← sum_mul]
  ring

end ErdosGPF
