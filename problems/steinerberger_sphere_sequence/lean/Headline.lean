module

public import problems.steinerberger_sphere_sequence.lean.IntervalEnergy
public import problems.steinerberger_sphere_sequence.lean.SpherePowerNegative
public import problems.steinerberger_sphere_sequence.lean.SphereDigital

@[expose] public section


noncomputable section
namespace SphereSequence
open Finset
open scoped ENNReal NNReal BigOperators

/-- Literal simultaneous statement, using the fixed explicit injective
sequence, after the normalized geometric block bound is assembled. -/
theorem simultaneous_of_block (hblock :
    ∀ a : ℝ, 0<a → a<2 → ∃ Q : ℝ, 0≤Q ∧ ∀ l m : ℕ, 1≤m →
      defect a (((6*4^m:ℕ):ℝ≥0)⁻¹ • intervalCounting point (6*(l*4^m)) (6*4^m)) sigma
        ≤ Q*(2/(2:ℝ)^m)^(2+a)) :
    Function.Injective point ∧ ∀ a:ℝ, 0<a → a<2 → ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,
      0 ≤ (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (point i) (point j)^a ∧
      (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (point i) (point j)^a ≤ C*(n:ℝ)^(1-a/2) := by
  refine ⟨point_injective,?_⟩
  intro a ha ha2
  obtain ⟨Q,hQ,hb⟩ := hblock a ha ha2
  obtain ⟨C,hC,h⟩ := prefix_energy_of_normalized_blocks a ha ha2
    (sphere_negative_type a ha ha2) point Q hQ hb
  refine ⟨C+1,by linarith,?_⟩
  intro n
  exact ⟨(h n).1, (h n).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))⟩

/-- The distance case of the simultaneous theorem is exactly the second
construction problem from section 15 of Steinerberger's open problems. -/
theorem distance_of_simultaneous
    (h : Function.Injective point ∧ ∀ a:ℝ, 0<a → a<2 → ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,
      0 ≤ (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (point i) (point j)^a ∧
      (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (point i) (point j)^a ≤ C*(n:ℝ)^(1-a/2)) :
    ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,
      (4/3:ℝ)*(n:ℝ)^2-C*Real.sqrt n ≤ ∑ i ∈ range n, ∑ j ∈ range n, dist (point i) (point j) := by
  obtain ⟨C,hC,hb⟩ := h.2 1 (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n
  have hh := (hb n).2
  have hi : I 1 = (4/3:ℝ) := by unfold I; norm_num [Real.rpow_two]
  rw [hi,show (1:ℝ)-1/2=1/2 by norm_num,← Real.sqrt_eq_rpow] at hh
  simp only [Real.rpow_one] at hh
  linarith

#print axioms simultaneous_of_block
#print axioms distance_of_simultaneous
end SphereSequence
