module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace LewEnergy

open scoped BigOperators

/-- The oriented pair has the smaller hole probability first.  No sign assumption on the
coherence or the edge energy is made.  This polynomial version has no division at the
endpoints of the probability simplex. -/
theorem pair_bound (τ p r q z : ℝ) (ht : 0 < τ) (hT : τ ≤ 1 / 4)
    (hp : 0 ≤ p) (hpr : p ≤ r) (hr : r ≤ 1) (hq : 0 ≤ q) (hqp : q ≤ p) :
    τ * p * (2*z-q) ≤ z^2 + (q-p*r)^2 + 8*τ^3*(1-p)*(p-q) := by
  have hw : 0 ≤ τ*p := mul_nonneg ht.le hp
  have he : 0 ≤ 8*τ^3*(1-p)*(p-q) := by
    have h1 : 0 ≤ 1 - p := sub_nonneg.mpr (hpr.trans hr)
    have h2 : 0 ≤ p - q := sub_nonneg.mpr hqp
    positivity
  have hsq := sq_nonneg (z-τ*p)
  by_cases h : τ*p ≤ q
  · nlinarith only [hsq, mul_nonneg hw (sub_nonneg.mpr h), sq_nonneg (q-p*r), he]
  · have hh : q < τ*p := lt_of_not_ge h
    by_cases hbig : 2*τ ≤ r
    · have hcov : τ*p ≤ p*r-q := by nlinarith only [hh, mul_nonneg hp (sub_nonneg.mpr hbig)]
      have hc := mul_self_le_mul_self hw hcov
      nlinarith only [hsq, hc, mul_nonneg hw hq, he]
    · have hsmall : p ≤ 2*τ := le_trans hpr (le_of_not_ge hbig)
      have hhalf : (1/2 : ℝ) ≤ 1-p := by linarith
      have hhalf' : p/2 ≤ p-q := by nlinarith only [hh, mul_nonneg hp (show 0 ≤ 1/2-τ by linarith)]
      have hf := mul_le_mul hhalf hhalf' (by linarith : 0 ≤ p/2) (by linarith : 0 ≤ 1-p)
      have hf' : p ≤ 4*((1-p)*(p-q)) := by linarith
      have he' := mul_le_mul_of_nonneg_left hf' (show 0 ≤ 2*τ^3 by positivity)
      have hu := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ τ^2*p by positivity)
      nlinarith only [hsq, he', hu, sq_nonneg (q-p*r), mul_nonneg hw hq]

/-- Finite row version.  `d` is any nonnegative majorant of the normalized square
covariance.  The conditional electron budget is in joint, division-free coordinates. -/
theorem row_bound {ι : Type*} (s : Finset ι) (τ k p : ℝ) (r q z d : ι → ℝ)
    (ht : 0 < τ) (hT : τ ≤ 1/4) (hk : 0 ≤ k) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hpr : ∀ j ∈ s, p ≤ r j) (hr : ∀ j ∈ s, r j ≤ 1)
    (hq : ∀ j ∈ s, 0 ≤ q j) (hqp : ∀ j ∈ s, q j ≤ p)
    (hd : ∀ j ∈ s, 0 ≤ d j) (hcov : ∀ j ∈ s, (q j-p*r j)^2 ≤ p*d j)
    (hcar : (∑ j ∈ s, (z j)^2) ≤ p*(1-p))
    (hcount : (∑ j ∈ s, (p-q j)) ≤ k*p) :
    τ * (∑ j ∈ s, (2*z j - q j)) ≤ (1-p)*(1+8*τ^3*k) + ∑ j ∈ s, d j := by
  by_cases hzero : p = 0
  · subst p
    have hz : ∀ j ∈ s, z j = 0 := by
      intro j hj
      have hh := Finset.single_le_sum (f := fun i ↦ (z i)^2) (fun i _ ↦ sq_nonneg (z i)) hj
      nlinarith [sq_nonneg (z j)]
    have he : (∑ j ∈ s, (2*z j-q j)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      rw [hz j hj]
      linarith [hq j hj]
    have hd' := Finset.sum_nonneg hd
    have hc : 0 ≤ 8*τ^3*k := by positivity
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht.le he, hd', hc]
  · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hzero)
    have h := Finset.sum_le_sum (s := s) (fun j hj => pair_bound τ p (r j) (q j) (z j) ht hT hp (hpr j hj) (hr j hj) (hq j hj) (hqp j hj))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have hcov' := Finset.sum_le_sum hcov
    rw [← Finset.mul_sum] at hcov'
    have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hm := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 8*τ^3*(1-p) by positivity)
    apply le_of_mul_le_mul_left (a := p) _ hp'
    nlinarith only [h, hcov', hm, hcar]

/-- A directed list of edges, each counted once and oriented from smaller to larger
occupation, is enough: neither adjacency matrices nor positive edge energies are required. -/
theorem path_bound {ι : Type*} (U : Finset ι) (N : ι → Finset ι)
    (τ k D : ℝ) (p : ι → ℝ) (q z d : ι → ι → ℝ)
    (ht : 0 < τ) (hT : τ ≤ 1/4) (hk : 0 ≤ k)
    (hp : ∀ i ∈ U, 0 ≤ p i) (hp1 : ∀ i ∈ U, p i ≤ 1)
    (hpr : ∀ i ∈ U, ∀ j ∈ N i, p i ≤ p j) (hr : ∀ i ∈ U, ∀ j ∈ N i, p j ≤ 1)
    (hq : ∀ i ∈ U, ∀ j ∈ N i, 0 ≤ q i j) (hqp : ∀ i ∈ U, ∀ j ∈ N i, q i j ≤ p i)
    (hd : ∀ i ∈ U, ∀ j ∈ N i, 0 ≤ d i j)
    (hcov : ∀ i ∈ U, ∀ j ∈ N i, (q i j-p i*p j)^2 ≤ p i*d i j)
    (hcar : ∀ i ∈ U, (∑ j ∈ N i, (z i j)^2) ≤ p i*(1-p i))
    (hcount : ∀ i ∈ U, (∑ j ∈ N i, (p i-q i j)) ≤ k*p i)
    (hholes : (∑ i ∈ U, (1-p i)) ≤ k) (hD : (∑ i ∈ U, ∑ j ∈ N i, d i j) ≤ D) :
    τ * (∑ i ∈ U, ∑ j ∈ N i, (2*z i j-q i j)) ≤ k+D+8*τ^3*k^2 := by
  have h := Finset.sum_le_sum (s := U) (fun i hi => row_bound (N i) τ k (p i) p (q i) (z i) (d i) ht hT hk (hp i hi) (hp1 i hi) (hpr i hi) (hr i hi) (hq i hi) (hqp i hi) (hd i hi) (hcov i hi) (hcar i hi) (hcount i hi))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have hh := mul_le_mul_of_nonneg_right hholes (show 0 ≤ 1+8*τ^3*k by positivity)
  nlinarith only [h, hh, hD]

/-- With the conventional endpoint value zero, a deterministic hole bit must have zero
covariance. This converts the actual pinning potential into the required majorant. -/
theorem covariance_majorant (p a : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : p=0 → a=0) (h1 : p=1 → a=0) :
    a^2 ≤ p*(a^2/(p*(1-p))) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, h0 h.symm]; simp
  rcases hp1.eq_or_lt with h' | h'
  · rw [h', h1 h']; simp
  have hdiff : 0 < 1-p := sub_pos.mpr h'
  have hden : 0 < p*(1-p) := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hden]
  nlinarith only [mul_nonneg (sq_nonneg a) (sq_nonneg p)]

end LewEnergy

#print axioms LewEnergy.pair_bound
#print axioms LewEnergy.row_bound
#print axioms LewEnergy.path_bound
#print axioms LewEnergy.covariance_majorant
