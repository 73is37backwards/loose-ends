module

public import problems.nathanson_binary_dense_comparison.lean.TailBounds
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open Filter Finset
open scoped Topology BigOperators
namespace DenseBinary.Fringe
noncomputable section

theorem nat_div_tendsto_atTop (C : ℕ) (hC : 0<C) :
    Tendsto (fun n : ℕ=>n/C) atTop atTop := by
  refine tendsto_atTop.2 fun k=>eventually_atTop.2 ⟨k*C,?_⟩
  intro n hn
  exact (Nat.le_div_iff_mul_le hC).mpr hn

/-- The factor polynomial in the interval length is absorbed by geometric decay,
including the integer floor in the exponent. -/
theorem plateau_tendsto_zero (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (C S A : ℕ) (hC : 0<C) (hA : 0<A) :
    Tendsto (fun H : ℕ=>((S:ℝ)*H+1)*r^((A*H)/C)) atTop (𝓝 0) := by
  let g : ℕ→ℝ := fun k=>((S:ℝ)*C+1)*((k:ℝ)+1)*r^k
  have hg : Tendsto g atTop (𝓝 0) := by
    have hg' := (tendsto_self_mul_const_pow_of_lt_one hr hr1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1)
    have h := hg'.const_mul ((S:ℝ)*C+1)
    convert h using 1
    · ext k
      dsimp [g]
      ring
    · simp
  have hdiv := nat_div_tendsto_atTop C hC
  refine squeeze_zero (fun H=>by positivity) (fun H=>?_ ) (hg.comp hdiv)
  have hAH : H≤A*H := by
    simpa using Nat.mul_le_mul_right H (show 1≤A by omega)
  have he : H/C≤A*H/C := Nat.div_le_div_right hAH
  have hp := pow_le_pow_of_le_one hr hr1.le he
  have hH : H≤C*(H/C+1) := by
    have hmod := Nat.mod_lt H hC
    have hh := Nat.mod_add_div H C
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hHr : (H:ℝ)≤(C:ℝ)*((H/C:ℕ)+1) := by exact_mod_cast hH
  have hS : ((S:ℝ)*H+1) ≤ ((S:ℝ)*C+1)*((H/C:ℕ)+1) := by
    have hh := mul_le_mul_of_nonneg_left hHr (Nat.cast_nonneg S)
    have hm : (1:ℝ)≤((H/C:ℕ):ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (H/C)]
    nlinarith
  exact mul_le_mul hS hp (pow_nonneg hr _) (by positivity)

/-- For any desired small failure budget, choose a fixed fringe width and then a
large enough interval length. -/
theorem fringe_budget_choose (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (C S A : ℕ) (hC : 0<C) (hA : 0<A) (ε : ℝ) (hε : 0<ε) :
    ∃ T H₀ : ℕ, C≤T ∧ ∀ H≥H₀,
      2*C*r^(T/C)/(1-r)+(S*H+1:ℕ)*r^(A*H/C) < ε := by
  have hfirst : Tendsto (fun T : ℕ=>2*(C:ℝ)*r^(T/C)/(1-r)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp (nat_div_tendsto_atTop C hC)
    simpa using (h.const_mul (2*(C:ℝ))).div_const (1-r)
  have hev1 := hfirst.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  obtain ⟨T0,hT0⟩ := eventually_atTop.1 hev1
  let T:=max C T0
  have ht := hT0 T (le_max_right _ _)
  have hsecond := plateau_tendsto_zero r hr hr1 C S A hC hA
  have hev2 := hsecond.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.1 hev2
  refine ⟨T,H₀,le_max_left _ _,?_⟩
  intro H hH
  have hh := hH₀ H hH
  change 2*(C:ℝ)*r^(T/C)/(1-r)<ε/2 at ht
  change ((S:ℝ)*H+1)*r^(A*H/C)<ε/2 at hh
  push_cast
  linarith

#print axioms plateau_tendsto_zero
#print axioms fringe_budget_choose
end
end DenseBinary.Fringe
