module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Real Set intervalIntegral

namespace HardySphereTravel
noncomputable section

def verticalPrimitive (z : ℝ) : ℝ :=
    Real.log (z + Real.sqrt ((4/5)^2 + z^2))

theorem vertical_derivative (z : ℝ) (hz : 0 ≤ z) :
    HasDerivAt verticalPrimitive (Real.sqrt ((4/5)^2+z^2))⁻¹ z := by
  have hpos : 0 < (4/5:ℝ)^2+z^2 := by positivity
  have hs : 0 < Real.sqrt ((4/5:ℝ)^2+z^2) := Real.sqrt_pos.2 hpos
  have hx : 0 < z+Real.sqrt ((4/5:ℝ)^2+z^2) := add_pos_of_nonneg_of_pos hz hs
  have hsq : HasDerivAt (fun t : ℝ => (4/5)^2+t^2) (2*z) z := by
    convert (hasDerivAt_id z).pow 2 |>.const_add ((4/5:ℝ)^2) using 1 <;> simp [id]
  have h := ((hasDerivAt_id z).add (hsq.sqrt hpos.ne')).log hx.ne'
  convert h using 1
  · rfl
  · simp only [id_eq, Pi.add_apply]
    field_simp [hs.ne',hx.ne']
    ring

theorem vertical_exact (H : ℝ) (hH : 3/5 ≤ H) :
    (∫ z in (3/5:ℝ)..H, (Real.sqrt ((4/5)^2+z^2))⁻¹) =
        Real.log ((H+Real.sqrt ((4/5)^2+H^2))/(8/5)) := by
  have hder : ∀ z ∈ uIcc (3/5:ℝ) H, HasDerivAt verticalPrimitive
      (Real.sqrt ((4/5)^2+z^2))⁻¹ z := by
    intro z hz
    rw [uIcc_of_le hH] at hz
    exact vertical_derivative z (by linarith [hz.1])
  have hcont : Continuous (fun z : ℝ => (Real.sqrt ((4/5)^2+z^2))⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro z
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  rw [integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  unfold verticalPrimitive
  have hroot : Real.sqrt ((4/5:ℝ)^2+(3/5)^2)=1 := by norm_num
  rw [hroot, show (3/5:ℝ)+1=8/5 by norm_num]
  symm
  exact Real.log_div (by positivity) (by norm_num)

theorem vertical_upper (H : ℝ) (hH : 1 ≤ H) :
    (∫ z in (3/5:ℝ)..H, (Real.sqrt ((4/5)^2+z^2))⁻¹) ≤
      Real.log H + Real.log (5/4) + H⁻¹^2 := by
  have hp : 0 < H := by linarith
  rw [vertical_exact H (by linarith)]
  have hs : Real.sqrt ((4/5:ℝ)^2+H^2) ≤ H+2/H := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [add_sq]
    have he : H*(2/H)=2 := by field_simp
    rw [mul_assoc, he]
    nlinarith [sq_nonneg (2/H)]
  have hratio : (H+Real.sqrt ((4/5)^2+H^2))/(8/5) ≤
      H*(5/4)*(1+H⁻¹^2) := by
    calc
      _ ≤ (H+(H+2/H))/(8/5) := by gcongr
      _ = _ := by field_simp; ring
  have hlog := Real.log_le_log (by positivity) hratio
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' (by norm_num)] at hlog
  have hrest := Real.log_le_sub_one_of_pos (x:=1+H⁻¹^2) (by positivity)
  linarith

end
end HardySphereTravel

#print axioms HardySphereTravel.vertical_derivative
#print axioms HardySphereTravel.vertical_exact
#print axioms HardySphereTravel.vertical_upper

end AvkhadievHardyProblem8
