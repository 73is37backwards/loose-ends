module

public import problems.steinerberger_distance_variance.lean.FourPairIntegral

@[expose] public section

noncomputable section
namespace DistanceVariance.FourPairIntegral
open MeasureTheory Set Real Function
/-- Substitute z=2x²−1 in the true four-dimensional angular chord integral;
the square roots reduce to a single polynomial on x∈[0,1]. -/
theorem four_chord_integral : (∫ z in (-1:ℝ)..1,Real.sqrt (2-2*z)*Real.sqrt (1-z^2))=32/15 := by
  let f:=fun z:ℝ=>Real.sqrt (2-2*z)*Real.sqrt (1-z^2)
  let g:=fun x:ℝ=>2*x^2-1
  have hd (x:ℝ) : HasDerivAt g (4*x) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul 2).sub_const 1 using 1
    · rfl
    · change 4*x=2*(2*x^1*1); ring
  have h:=intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=1) (f:=g) (f':=fun x=>4*x)
       (g:=f) (fun x _=>hd x) (by fun_prop) (by dsimp [f]; fun_prop)
  have he (x:ℝ) (hx:x∈Icc (0:ℝ) 1) : f (g x)*(4*x) = 16*x^2-16*x^4 := by
    have H1 : 0 ≤ 1-x^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])]
    have hc : 0≤2*x:=by linarith [hx.1]
    have ha : Real.sqrt (2-2*g x)=2*Real.sqrt (1-x^2) := by
      conv_lhs => rw [show 2-2*g x=(2:ℝ)^2*(1-x^2) by dsimp [g]; ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
    have hb : Real.sqrt (1-(g x)^2)=(2*x)*Real.sqrt (1-x^2) := by
      conv_lhs => rw [show 1-(g x)^2=(2*x)^2*(1-x^2) by dsimp [g]; ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]
    unfold f; rw [ha,hb]
    nlinarith only [congrArg (fun z:ℝ=>16*x^2*z) (Real.sq_sqrt H1)]
  have g0 : g 0= -1 := by norm_num [g]
  have g1 : g 1=1 := by norm_num [g]
  change (∫ z in (-1:ℝ)..1, f z)=_
  rw [←g0,←g1,←h]
  have E : (∫ x in (0:ℝ)..1,f (g x)*(4*x))=∫ x in (0:ℝ)..1,16*x^2-16*x^4 := by
    apply intervalIntegral.integral_congr; intro x hx; exact he x (by simpa only [uIcc_of_le zero_le_one] using hx)
  simp only [comp_apply]; rw [E,intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x:ℝ=>16*x^2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x:ℝ=>16*x^4)).intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  norm_num [integral_pow]

theorem four_chord_normalized : (2/π)*(∫ z in Icc (-1:ℝ) 1,Real.sqrt (2-2*z)*Real.sqrt (1-z^2))=fourChord := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num),four_chord_integral]; unfold fourChord; ring
#print axioms four_chord_integral
#print axioms four_chord_normalized
end DistanceVariance.FourPairIntegral
