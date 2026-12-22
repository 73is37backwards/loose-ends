module
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerMeans
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerLikelihood
@[expose] public section
open Finset
open scoped BigOperators
namespace Occupancy
noncomputable section

/-- A lower bound on log (1+1/p) sufficient for the likelihood ratio. -/
theorem log_likelihood_local {p:ℕ} (hp:0<p) :
    1/((p:ℝ)+1)≤Real.log (1+1/(p:ℝ)) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hpos:0<(1+1/(p:ℝ)):=by positivity
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at H
  have he:1-(1+1/(p:ℝ))⁻¹=1/((p:ℝ)+1):=by
    field_simp [hp0.ne',show (p:ℝ)+1≠0 by positivity]; ring
  linarith

theorem lower_likelihood_product (hM:MertensRecipQuant) :
    ∃ c:ℝ,0<c ∧ ∀ j:ℕ,c*Real.exp (j:ℝ)≤∏ p∈lowerPrimes j,(1+1/(p:ℝ)) := by
  obtain ⟨C,hC,hmean⟩:=tilted_mean hM
  refine ⟨Real.exp (-C/2),Real.exp_pos _,?_⟩
  intro j
  have hp (p:ℕ) (h:p∈lowerPrimes j):0<p := (mem_logPrimes.mp h).1.pos
  have hprod:0<∏p∈lowerPrimes j,(1+1/(p:ℝ)):=prod_pos (fun p h=>by have:=hp p h;positivity)
  have hl : (∑ p∈lowerPrimes j,Real.log (1+1/(p:ℝ)))≥
      ∑ p∈lowerPrimes j\lowerPrimes 0,1/((p:ℝ)+1) := by
    apply (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _=>by positivity)).trans
    exact sum_le_sum (fun p hp'=>log_likelihood_local (hp p hp'))
  have H := (abs_le.mp (hmean 0 j (Nat.zero_le _))).1
  simp only [Nat.cast_zero,sub_zero] at H
  unfold lowerMean at H
  have hsum : (∑ p∈lowerPrimes j\lowerPrimes 0,2/((p:ℝ)+1)) =
      2*(∑ p∈lowerPrimes j\lowerPrimes 0,1/((p:ℝ)+1)) := by rw [mul_sum];simp_rw [mul_one_div]
  rw [hsum] at H
  have hlog : Real.log (∏ p∈lowerPrimes j,(1+1/(p:ℝ)))≥(j:ℝ)-C/2 := by
    rw [Real.log_prod (fun (p:ℕ) hp'=>show 1+1/(p:ℝ)≠0 by have:=hp p hp';positivity)]
    linarith
  rw [←Real.exp_add]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hprod] at he
  convert he using 1; ring_nf

theorem likelihoodFactor_exp_lower (P:Finset ℕ) (S A:Finset P) (c:ℝ) (j:ℕ)
    (_hc:0≤c) (hprod:c*Real.exp (j:ℝ)≤∏i∈S,(1+1/(i.val:ℝ))) :
    c*Real.exp (-(Real.log 2*(A.card:ℝ)-(j:ℝ)))≤likelihoodFactor P S A := by
  unfold likelihoodFactor
  have he: (1/2:ℝ)^A.card=Real.exp (-(Real.log 2*(A.card:ℝ))) := by
    rw [Real.exp_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num:0<(2:ℝ))]
    simp
  rw [he]
  have H:=mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-(Real.log 2*(A.card:ℝ))))
  rw [mul_assoc,←Real.exp_add] at H
  convert H using 1; ring_nf

#print axioms lower_likelihood_product
#print axioms likelihoodFactor_exp_lower
end
end Occupancy

