module

public import problems.erdos_divisor_gap_ratio_continuity.lean.EnvelopeCore
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic

@[expose] public section

open MeasureTheory Set
namespace GapRatio
noncomputable section
open Occupancy

theorem envelope_cover_lower (s:ℝ) (hs:0<s) (A:Finset ℝ) :
    Real.exp (-s)*length 1 A≤∫ x,envelope s A x := by
  let f : ℝ→ℝ := (cover 1 A).indicator (fun _=>Real.exp (-s))
  have hi : Integrable f := by
    unfold f
    rw [integrable_indicator_iff (cover_measurable _ _)]
    exact integrableOn_const (cover_finite _ _)
  have he : ∀ x:ℝ,f x≤envelope s A x := by
    intro x
    by_cases hx:x∈cover 1 A
    · obtain ⟨a,ha,hax,hx1⟩:=cover_mem.mp hx
      rw [show f x=Real.exp (-s) by simp [f,hx]]
      apply (le_trans _ (kernel_le_envelope s A a x ha))
      rw [kernel,ite_eq_left hax]
      apply Real.exp_le_exp.mpr
      nlinarith
    · rw [show f x=0 by simp [f,hx]]
      exact envelope_nonneg _ _ _
  have H := integral_mono hi (envelope_integrable s A hs) he
  rw [show (∫ x,f x)=Real.exp (-s)*length 1 A by
    unfold f length
    rw [integral_indicator_const _ (cover_measurable _ _),smul_eq_mul,mul_comm]] at H
  exact H

theorem dyadic_envelope_lower (r:ℝ) (hr:0<r) (n:ℕ) :
    (r*Real.log 2*Real.exp (-(r*Real.log 2)))*occupancy n ≤
      (r*Real.log 2)*(∫ x,envelope (r*Real.log 2) (divisorCenters n) x)/(n.divisors.card:ℝ) := by
  have hs : 0<r*Real.log 2 := mul_pos hr (Real.log_pos (by norm_num))
  have H := mul_le_mul_of_nonneg_left (envelope_cover_lower _ hs (divisorCenters n)) hs.le
  unfold occupancy
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert H using 1
  ring

end
end GapRatio

#print axioms GapRatio.envelope_cover_lower
#print axioms GapRatio.dyadic_envelope_lower

