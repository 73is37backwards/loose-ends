module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- The two bounds required of the finite counterexample family. -/
def LinearThresholdCounterfamily (c C:ℝ) : Prop :=
  ∀ᶠ n:ℕ in atTop,∃ A:Set ℕ,A⊆↑(Icc 1 n) ∧
    c*ell n*log (ell n)≤H A n ∧ (D A n:ℝ)≤C*ell n*log (ell n)

/-- A common bounded divisor-to-mass ratio while the mass is an unbounded
multiple of log log n refutes the stronger linear threshold. -/
theorem linear_threshold_fails_from_family {c C:ℝ} (hc:0<c) (hC:0<C)
    (hfamily:LinearThresholdCounterfamily c C) :
    ∃ ω:ℝ,0<ω ∧ ∀ t:ℝ,∀ᶠ n:ℕ in atTop,∃ A:Set ℕ,A⊆↑(Icc 1 n) ∧
      t*ell n<H A n ∧ (D A n:ℝ)≤ω*H A n := by
  let ω:=C/c
  have hω:0<ω:=by dsimp [ω];positivity
  refine ⟨ω,hω,?_⟩
  intro t
  have hlog : Tendsto (fun n:ℕ=>log (ell n)) atTop atTop := Real.tendsto_log_atTop.comp ell_top
  filter_upwards [hfamily,ell_top.eventually_gt_atTop 0,hlog.eventually_gt_atTop (t/c)] with n hn hL ht
  obtain ⟨A,hsub,hH,hD⟩:=hn
  have hmass : t*ell n < c*ell n*log (ell n) := by
    have H := (div_lt_iff₀ hc).mp ht
    have J := mul_lt_mul_of_pos_right H hL
    nlinarith only [J]
  have hbound : C*ell n*log (ell n)≤ω*H A n := by
    have H := mul_le_mul_of_nonneg_left hH hω.le
    have hωc : ω*c=C := by dsimp [ω];field_simp
    calc
      _ = ω*(c*ell n*log (ell n)) := by rw [←hωc];ring
      _ ≤ _ := H
  exact ⟨A,hsub,hmass.trans_le hH,hD.trans hbound⟩

/-- Literal negation, with the original real variable and a finite witness
at arbitrarily large integer values of x. -/
theorem linear_threshold_refutation_from_family {c C:ℝ} (hc:0<c) (hC:0<C)
    (hfamily:LinearThresholdCounterfamily c C) :
    ∃ ω:ℝ,0<ω ∧ ∀ t x₀:ℝ,∃ x:ℝ,x₀<x ∧ ∃ A:Set ℕ,A⊆↑(Icc 1 ⌊x⌋₊) ∧
      t*log (log x)<H A ⌊x⌋₊ ∧ (D A ⌊x⌋₊:ℝ)≤ω*H A ⌊x⌋₊ := by
  obtain ⟨ω,hω,h⟩:=linear_threshold_fails_from_family hc hC hfamily
  refine ⟨ω,hω,?_⟩
  intro t x₀
  obtain ⟨n₀,hn₀⟩:=eventually_atTop.1 (h t)
  let n:=max n₀ (⌊max 0 x₀⌋₊+1)
  have hn:n₀≤n:=le_max_left _ _
  have hx0:x₀<(n:ℝ) := by
    have H := Nat.lt_floor_add_one (max 0 x₀)
    have J : ((⌊max 0 x₀⌋₊:ℕ):ℝ)+1≤(n:ℝ) := by exact_mod_cast (le_max_right n₀ (⌊max 0 x₀⌋₊+1))
    exact (le_max_right _ _).trans_lt (H.trans_le J)
  obtain ⟨A,hsub,hH,hD⟩:=hn₀ n hn
  refine ⟨n,hx0,A,?_,?_,?_⟩
  · simpa only [Nat.floor_natCast] using hsub
  · simpa only [Nat.floor_natCast,ell] using hH
  · simpa only [Nat.floor_natCast] using hD

#print axioms linear_threshold_fails_from_family
#print axioms linear_threshold_refutation_from_family
end ErdosSarkozySharp
