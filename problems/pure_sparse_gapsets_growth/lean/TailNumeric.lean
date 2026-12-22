module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section


open Finset
namespace GapsetGrowth
noncomputable section

def tailX : ℝ := 21/50
def tailP : ℝ := 2*tailX+tailX^2
def tailB : ℝ := tailX*(1+tailX+tailX^2)
def tailQ : ℝ := tailP^2 - tailX^2
def tailRho : ℝ := tailQ/tailP^2
def tailS : ℝ := 199/200

theorem tailP_ge_one : 1 ≤ tailP := by norm_num [tailP,tailX]
theorem tailQ_pos : 0 < tailQ := by norm_num [tailQ,tailP,tailX]
theorem tailRho_pos : 0 < tailRho := by norm_num [tailRho,tailQ,tailP,tailX]
theorem tailRho_le_one : tailRho ≤ 1 := by norm_num [tailRho,tailQ,tailP,tailX]
theorem tailB_le : tailB ≤ (3/4:ℝ) := by norm_num [tailB,tailX]
theorem tailPB_le : tailP*tailB ≤ (3/4:ℝ) := by norm_num [tailP,tailB,tailX]
theorem tailS_pos : 0<tailS := by norm_num [tailS]
theorem tailS_le_one : tailS ≤ 1 := by norm_num [tailS]

theorem finite_geom_le (x : ℝ) (hx : 0≤x) (hx1 : x<1) (N : ℕ) :
    ∑ i ∈ range N, x^i ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx1)).2
  rw [geom_sum_mul_of_le_one hx1.le]
  have h := pow_nonneg hx N
  linarith

theorem power_q_bound (d : ℕ) :
    (d:ℝ)*(3/4:ℝ)^d ≤ 7*(7/8:ℝ)^d := by
  have hh : (d:ℝ)*(6/7:ℝ)^d ≤ 7 := calc
    _ = ∑ i ∈ range d, (6/7:ℝ)^d := by simp
    _ ≤ ∑ i ∈ range d, (6/7:ℝ)^i := by
      apply sum_le_sum
      intro i hi
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      exact (mem_range.mp hi).le
    _ ≤ 7 := by
      have h := finite_geom_le (6/7) (by norm_num) (by norm_num) d
      norm_num at h
      exact h
  have h := mul_le_mul_of_nonneg_right hh (pow_nonneg (by norm_num : 0≤(7/8:ℝ)) d)
  convert h using 1
  rw [mul_assoc, ← mul_pow]
  norm_num

theorem finite_weighted_geom (N : ℕ) :
    ∑ d ∈ range N, (d:ℝ)*(3/4:ℝ)^d ≤ 56 := calc
  _ ≤ ∑ d ∈ range N, 7*(7/8:ℝ)^d := by
    exact sum_le_sum fun d _ => power_q_bound d
  _ = 7*(∑ d ∈ range N, (7/8:ℝ)^d) := by rw [mul_sum]
  _ ≤ 56 := by
    have h := finite_geom_le (7/8) (by norm_num) (by norm_num) N
    norm_num at h
    linarith

/-- Rational envelope for the weighted independent matching loss.
The relation v≤12k+12 comes from the explicit second-matching construction. -/
theorem suppression_bound (v r k : ℕ)
    (hr : 2*r ≤ v) (hk : v ≤ 12*k+12) (hkr : 2*k ≤ r) :
    tailQ^k * tailP^(r-2*k) ≤ 2*tailS^v := by
  let l := v/12
  have hl : l≤k+1 := by omega
  have hrl : r≤6*l+6 := by omega
  have hlv : v≤12*l+12 := by omega
  have hp0 : 0<tailP := lt_of_lt_of_le zero_lt_one tailP_ge_one
  have hrho0 := tailRho_pos
  have hrho1 := tailRho_le_one
  have hsplit : tailP^r = tailP^(r-2*k)*tailP^(2*k) := by
    rw [← pow_add]; congr 1; omega
  have hfactor : tailQ^k * tailP^(r-2*k) = tailP^r * tailRho^k := by
    rw [tailRho,div_pow,hsplit,pow_mul]
    field_simp [hp0.ne']
  have hp : tailP^r ≤ tailP^(6*l+6) := pow_le_pow_right₀ tailP_ge_one hrl
  have hq : tailRho^(k+1) ≤ tailRho^l := pow_le_pow_of_le_one hrho0.le hrho1 hl
  have hle : tailP^r * tailRho^k * tailRho ≤ tailP^6 * (tailP^6*tailRho)^l := by
    calc
      _ = tailP^r * tailRho^(k+1) := by rw [pow_succ,mul_assoc]
      _ ≤ tailP^(6*l+6)*tailRho^l := mul_le_mul hp hq (pow_nonneg hrho0.le _) (pow_nonneg hp0.le _)
      _ = _ := by rw [pow_add,pow_mul,mul_pow]; ring
  have hA : tailP^6*tailRho ≤ tailS^12 := by
    norm_num [tailP,tailRho,tailQ,tailX,tailS]
  have hstep : (tailP^6*tailRho)^l ≤ tailS^(12*l) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hA _
  have hsv : tailS^(12*l)*tailS^12 ≤ tailS^v := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one tailS_pos.le tailS_le_one hlv
  have hconst : tailP^6 ≤ 2*tailRho*tailS^12 := by
    norm_num [tailP,tailRho,tailQ,tailX,tailS]
  rw [hfactor]
  apply (le_of_mul_le_mul_right ?_ hrho0)
  calc
    _ ≤ tailP^6*(tailP^6*tailRho)^l := hle
    _ ≤ tailP^6*tailS^(12*l) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hp0.le _)
    _ ≤ (2*tailRho*tailS^12)*tailS^(12*l) := mul_le_mul_of_nonneg_right hconst (pow_nonneg tailS_pos.le _)
    _ = 2*tailRho*(tailS^(12*l)*tailS^12) := by ring
    _ ≤ 2*tailRho*tailS^v := mul_le_mul_of_nonneg_left hsv (by positivity)
    _ = 2*tailS^v*tailRho := by ring

/-- The large upper-segment case d≥v/2 needs no second matching. -/
theorem large_segment_bound (v r d : ℕ) (h : v ≤ 2*d) (hr : 2*r ≤ v) :
    tailP^r*tailB^d ≤ (3/4:ℝ)^d := by
  have hP : tailP^r ≤ tailP^d := pow_le_pow_right₀ tailP_ge_one (by omega)
  calc
    _ ≤ tailP^d*tailB^d := mul_le_mul_of_nonneg_right hP (pow_nonneg (by norm_num [tailB,tailX]) _)
    _ = (tailP*tailB)^d := by rw [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by norm_num [tailP,tailB,tailX]) tailPB_le _

/-- Uniform finite bound on the positive-onset remainder, with estimates from the
large and small upper-segment cases. This does not assume any convergence of a
series or any coefficient bound. -/
theorem positiveEnvelope_sum (N M : ℕ) (F : ℕ → ℕ → ℝ)
    (hLarge : ∀ v d, v≤2*d → F v d ≤ (3/4:ℝ)^d)
    (hSmall : ∀ v d, 2*d<v → F v d ≤ 2*(d:ℝ)*(3/4:ℝ)^d*tailS^v) :
    ∑ d ∈ range N, ∑ v ∈ range M, F v d ≤ 22516 := by
  have hsm : ∑ v ∈ range M, tailS^v ≤ 200 := by
    have h := finite_geom_le tailS tailS_pos.le (by norm_num [tailS]) M
    norm_num [tailS] at h ⊢
    exact h
  have hper (d : ℕ) : ∑ v ∈ range M, F v d ≤ (402*(d:ℝ)+1)*(3/4:ℝ)^d := by
    let A := (range M).filter fun v => v≤2*d
    let B := (range M).filter fun v => ¬ v≤2*d
    have hA : A.card ≤ 2*d+1 := by
      have hs : A⊆range (2*d+1) := by
        intro v hv
        exact mem_range.mpr (by have := (mem_filter.mp hv).2; omega)
      exact (card_le_card hs).trans_eq (card_range _)
    have hA' : ∑ v ∈ A, F v d ≤ (2*(d:ℝ)+1)*(3/4:ℝ)^d := calc
      _ ≤ ∑ v ∈ A, (3/4:ℝ)^d := by
        apply sum_le_sum; intro v hv; exact hLarge v d (mem_filter.mp hv).2
      _ = (A.card:ℝ)*(3/4:ℝ)^d := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
        exact_mod_cast hA
    have hB' : ∑ v ∈ B, F v d ≤ 400*(d:ℝ)*(3/4:ℝ)^d := calc
      _ ≤ ∑ v ∈ B, 2*(d:ℝ)*(3/4:ℝ)^d*tailS^v := by
        apply sum_le_sum; intro v hv; exact hSmall v d (not_le.mp (mem_filter.mp hv).2)
      _ ≤ ∑ v ∈ range M, 2*(d:ℝ)*(3/4:ℝ)^d*tailS^v := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro v hv hnv
        exact mul_nonneg (by positivity) (pow_nonneg tailS_pos.le _)
      _ = 2*(d:ℝ)*(3/4:ℝ)^d*(∑ v ∈ range M, tailS^v) := by rw [mul_sum]
      _ ≤ 2*(d:ℝ)*(3/4:ℝ)^d*200 := mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = _ := by ring
    rw [← sum_filter_add_sum_filter_not (s:=range M) (p:=fun v => v≤2*d)]
    change (∑ v ∈ A, F v d)+(∑ v ∈ B, F v d) ≤ _
    calc
      _ ≤ (2*(d:ℝ)+1)*(3/4:ℝ)^d + 400*(d:ℝ)*(3/4:ℝ)^d := add_le_add hA' hB'
      _ = _ := by ring
  calc
    _ ≤ ∑ d ∈ range N, (402*(d:ℝ)+1)*(3/4:ℝ)^d := by
      apply sum_le_sum; intro d hd; exact hper d
    _ = 402*(∑ d ∈ range N, (d:ℝ)*(3/4:ℝ)^d) + ∑ d ∈ range N,(3/4:ℝ)^d := by
      simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,mul_sum]
    _ ≤ 402*56+4 := by
      have h1 := finite_weighted_geom N
      have h2 := finite_geom_le (3/4) (by norm_num) (by norm_num) N
      norm_num at h2
      linarith
    _ = 22516 := by norm_num

#print axioms suppression_bound
#print axioms positiveEnvelope_sum
end
end GapsetGrowth
