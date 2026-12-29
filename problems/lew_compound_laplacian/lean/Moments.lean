module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace LewEnergy

open scoped BigOperators

/-- Multiply the individual-configuration electron budget by the weight of the hole at a
fixed vertex, then sum.  No normalization or independence is needed for this identity. -/
theorem row_moment {α ι : Type*} (Ω : Finset α) (s : Finset ι) (k : ℝ)
    (μ x : α → ℝ) (y : α → ι → ℝ) (hμ : ∀ a ∈ Ω, 0 ≤ μ a) (hx : ∀ a ∈ Ω, 0 ≤ x a)
    (he : ∀ a ∈ Ω, (∑ j ∈ s, (1-y a j)) ≤ k) :
    (∑ j ∈ s, ((∑ a ∈ Ω, μ a*x a) - ∑ a ∈ Ω, μ a*x a*y a j)) ≤
      k * (∑ a ∈ Ω, μ a*x a) := by
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [show ∀ (u v : ℝ), u-u*v = u*(1-v) by intro u v; rw [mul_sub, mul_one], ← Finset.mul_sum]
  rw [mul_comm k, Finset.sum_mul]
  exact Finset.sum_le_sum (fun a ha ↦ mul_le_mul_of_nonneg_left (he a ha) (mul_nonneg (hμ a ha) (hx a ha)))

/-- The same joint row bound for conditional occupation probabilities.  Zero-mass
branches are harmless under Lean's total division convention. -/
theorem conditional_row_moment {α ι : Type*} (Ω : Finset α) (s : Finset ι) (k : ℝ)
    (μ x : α → ℝ) (y : α → ι → ℝ) (hμ : ∀ a ∈ Ω, 0 ≤ μ a) (hx : ∀ a ∈ Ω, 0 ≤ x a)
    (he : ∀ a ∈ Ω, (∑ j ∈ s, (1-y a j)) ≤ k) :
    (∑ j ∈ s, ((∑ a ∈ Ω, μ a*x a)/(∑ a ∈ Ω, μ a) - (∑ a ∈ Ω, μ a*x a*y a j)/(∑ a ∈ Ω, μ a))) ≤
      k * ((∑ a ∈ Ω, μ a*x a)/(∑ a ∈ Ω, μ a)) := by
  simp only [← sub_div, ← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (row_moment Ω s k μ x y hμ hx he) (Finset.sum_nonneg hμ)

/-- Joint finite moments of bounded bits obey the Fréchet inequalities. In particular
`p = 0` or `p = 1` forces the covariance of that vertex with any other to vanish. -/
theorem frechet {α : Type*} (Ω : Finset α) (μ x y : α → ℝ)
    (hμ : ∀ a ∈ Ω, 0 ≤ μ a) (h1 : ∑ a ∈ Ω, μ a = 1)
    (hx : ∀ a ∈ Ω, 0 ≤ x a ∧ x a ≤ 1) (hy : ∀ a ∈ Ω, 0 ≤ y a ∧ y a ≤ 1) :
    let p := ∑ a ∈ Ω, μ a*x a
    let r := ∑ a ∈ Ω, μ a*y a
    let q := ∑ a ∈ Ω, μ a*x a*y a
    0 ≤ q ∧ q ≤ p ∧ q ≤ r ∧ p+r-1 ≤ q := by
  dsimp only
  refine ⟨Finset.sum_nonneg (fun a ha ↦ mul_nonneg (mul_nonneg (hμ a ha) (hx a ha).1) (hy a ha).1), ?_, ?_, ?_⟩
  · apply Finset.sum_le_sum
    intro a ha
    exact mul_le_of_le_one_right (mul_nonneg (hμ a ha) (hx a ha).1) (hy a ha).2
  · apply Finset.sum_le_sum
    intro a ha
    have h := mul_le_of_le_one_right (mul_nonneg (hμ a ha) (hy a ha).1) (hx a ha).2
    linarith only [h]
  · rw [← h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro a ha
    have h := mul_nonneg (hμ a ha) (mul_nonneg (sub_nonneg.mpr (hx a ha).2) (sub_nonneg.mpr (hy a ha).2))
    linarith only [h]

theorem endpoint_covariance (p r q : ℝ) (hq : 0 ≤ q) (hqp : q ≤ p) (hqr : q ≤ r)
    (hl : p+r-1 ≤ q) (h : p=0 ∨ p=1) : q-p*r=0 := by
  rcases h with rfl | rfl <;> linarith

end LewEnergy

#print axioms LewEnergy.row_moment
#print axioms LewEnergy.conditional_row_moment
#print axioms LewEnergy.frechet
#print axioms LewEnergy.endpoint_covariance
