module
public import problems.erdos_sarkozy_divisor_constant.lean.QuarterFamily
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical
set_option autoImplicit false

theorem dilate_ge_self {δ:ℝ} (hδ:0<δ) {n:ℕ} (hn:2≤n) :
    n≤dilate δ n := by
  apply Nat.le_floor
  have hnR : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  calc
    (n:ℝ)=(n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _≤(n:ℝ)^(1+δ) := Real.rpow_le_rpow_of_exponent_le hnR (by linarith)

theorem ell_dilate_le {δ:ℝ} (hδ:0<δ) {n:ℕ} (hn:2≤n) :
    ell (dilate δ n)≤ell n+log (1+δ) := by
  have hd := dilate_ge_self hδ hn
  have hN : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hY : (1:ℝ)<dilate δ n := by exact_mod_cast (show 1<dilate δ n by omega)
  have H := Real.log_le_log (by linarith : 0<(dilate δ n:ℝ))
    (Nat.floor_le (show 0≤(n:ℝ)^(1+δ) by positivity))
  rw [Real.log_rpow (by linarith : 0<(n:ℝ))] at H
  have J := Real.log_le_log (Real.log_pos hY) H
  rw [Real.log_mul (by linarith : (1+δ)≠0) (Real.log_pos hN).ne'] at J
  exact J.trans_eq (add_comm _ _)

/-- A finite family with a score cap and a minimum score per prime has
uniformly few divisors of every integer up to the dilated cutoff. -/
theorem quarter_divisor_log_bound {δ:ℝ} (hδ:0<δ) {n:ℕ} (hn:2≤n)
    (P:Finset ℕ) {M η B:ℝ} (hM:0<M) (hη:0≤η) (hB:0<B)
    (hP:∀p∈P,Nat.Prime p) (hmin:∀p∈P,B≤ell n-ell p) :
    log (D (quarterFamily n P M η:Set ℕ) (dilate δ n):ℝ)≤(1+η)*M^2*(1+log (1+δ)/B)+1 := by
  let A : Set ℕ := quarterFamily n P M η
  let Y := dilate δ n
  let C := (1+η)*M^2*(1+log (1+δ)/B)
  have hY : 2≤Y := hn.trans (dilate_ge_self hδ hn)
  have hL : 0≤log (1+δ) := Real.log_nonneg (by linarith)
  have hC : 0≤C := by positivity
  have hsq : ∀a∈A,Squarefree a := fun a ha=>quarter_family_squarefree hP ha
  have hscore : ∀a∈A,∑p∈a.primeFactors,(ell Y-ell p)≤C := by
    intro a ha
    obtain ⟨hsub,hgood⟩:=quarter_family_factors hP ha
    have hc : (a.primeFactors.card:ℝ)*B≤quarterScore n a.primeFactors := by
      unfold quarterScore
      rw [←show ∑ _p∈a.primeFactors,B=(a.primeFactors.card:ℝ)*B by simp]
      exact sum_le_sum (fun p hp=>hmin p (hsub hp))
    have hc' : (a.primeFactors.card:ℝ)≤((1+η)*M^2)/B :=
      (le_div_iff₀ hB).mpr (hc.trans hgood.2.2)
    calc
      _≤∑p∈a.primeFactors,(ell n-ell p+log (1+δ)) := by
        apply sum_le_sum
        intro p hp
        linarith [ell_dilate_le hδ hn]
      _=quarterScore n a.primeFactors+(a.primeFactors.card:ℝ)*log (1+δ) := by
        simp [quarterScore,sum_add_distrib]
      _≤(1+η)*M^2+((1+η)*M^2/B)*log (1+δ) := add_le_add hgood.2.2 (mul_le_mul_of_nonneg_right hc' hL)
      _=C := by unfold C; ring
  have hD : (D A Y:ℝ)≤exp (C+1) := by
    have H : D A Y≤⌊exp (C+1)⌋₊ := by
      unfold D
      apply Finset.sup_le
      intro N hN
      obtain ⟨hN1,hNY⟩:=mem_Icc.mp hN
      apply Nat.le_floor
      exact weighted_divisor_bound hN1 hY hNY C hsq (fun a ha _=>hscore a ha)
    exact (by exact_mod_cast H : (D A Y:ℝ)≤(⌊exp (C+1)⌋₊:ℕ)).trans (Nat.floor_le (exp_nonneg _))
  by_cases h0:D A Y=0
  · change log (D A Y:ℝ)≤C+1
    rw [h0,Nat.cast_zero,Real.log_zero]
    linarith
  · have hpos : (0:ℝ)<D A Y := by exact_mod_cast Nat.pos_of_ne_zero h0
    have H := Real.log_le_log hpos hD
    rwa [Real.log_exp] at H

#print axioms quarter_divisor_log_bound
end ErdosSarkozySharp
