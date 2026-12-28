module
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric Real intervalIntegral
namespace HardyConvexTravel
noncomputable section

/-- Convex interpolation of two inscribed metric balls with their actual
radii. This holds in any real normed vector space. -/
theorem interpolated_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) {x y : E} {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : ball x a ⊆ U) (hy : ball y b ⊆ U) :
    ball ((1-t) • x+t • y) ((1-t)*a+t*b) ⊆ U := by
  let c := (1-t)*a+t*b
  have hc : 0 < c := by
    rcases eq_or_lt_of_le ht with h | h
    · simp [c, ← h,ha]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos h hb)
  intro z hz
  let v := z-((1-t) • x+t • y)
  have hv : ‖v‖ < c := by
    simpa [mem_ball, dist_eq_norm, v, c] using hz
  have hax : x+(a/c) • v ∈ ball x a := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos ha hc)]
    calc
      (a/c)*‖v‖ < (a/c)*c := mul_lt_mul_of_pos_left hv (div_pos ha hc)
      _ = a := by field_simp
  have hby : y+(b/c) • v ∈ ball y b := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hb hc)]
    calc
      (b/c)*‖v‖ < (b/c)*c := mul_lt_mul_of_pos_left hv (div_pos hb hc)
      _ = b := by field_simp
  have h := hU (hx hax) (hy hby) (show 0 ≤ 1-t by linarith) ht (show 1-t+t=1 by ring)
  have hcoef : (1-t)*(a/c)+t*(b/c)=1 := by
    field_simp
    unfold c
    ring
  have hz' : (1-t) • (x+(a/c) • v)+t • (y+(b/c) • v)=z := by
    rw [smul_add, smul_add, smul_smul, smul_smul,
      show (1-t) • x+((1-t)*(a/c)) • v+(t • y+(t*(b/c)) • v)=
      ((1-t) • x+t • y)+(((1-t)*(a/c)) • v+(t*(b/c)) • v) by abel,
      ← add_smul, hcoef, one_smul]
    simp [v]
  exact hz' ▸ h

theorem affine_radius_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Icc (0:ℝ) 1) : 0 < (1-t)*a+t*b := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · simpa [← h] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) ha.le) (mul_pos h hb)

/-- Exact inverse-clearance integral for a straight segment between the
two inscribed balls. -/
theorem affine_inverse_integral {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    (∫ t in (0:ℝ)..1, ((1-t)*a+t*b)⁻¹) = Real.log (a/b)/(a-b) := by
  have ha := hb.trans hab
  let f : ℝ → ℝ := fun t => Real.log ((1-t)*a+t*b)/(b-a)
  have hf : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt f (((1-t)*a+t*b)⁻¹) t := by
    intro t ht
    have hp := affine_radius_pos ha hb (by simpa only [uIcc_of_le zero_le_one] using ht)
    have hlin : HasDerivAt (fun t : ℝ => (1-t)*a+t*b) (b-a) t := by
      convert (((hasDerivAt_id t).const_sub 1).mul_const a).add ((hasDerivAt_id t).mul_const b) using 1
      · funext x; simp [Pi.add_apply, id_eq]
      · simp; ring
    convert (hlin.log hp.ne').div_const (b-a) using 1
    field_simp [hp.ne',sub_ne_zero.mpr hab.ne]
  have hi : IntervalIntegrable (fun t : ℝ => ((1-t)*a+t*b)⁻¹) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hc : Continuous (fun t : ℝ => (1-t)*a+t*b) := by fun_prop
    apply hc.continuousOn.inv₀
    intro t ht
    exact (affine_radius_pos ha hb (by simpa only [uIcc_of_le zero_le_one] using ht)).ne'
  rw [integral_eq_sub_of_hasDerivAt hf hi]
  dsimp [f]
  simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
  rw [Real.log_div ha.ne' hb.ne']
  field_simp [sub_ne_zero.mpr hab.ne,sub_ne_zero.mpr hab.ne']
  ring

end
end HardyConvexTravel

#print axioms HardyConvexTravel.interpolated_ball
#print axioms HardyConvexTravel.affine_radius_pos
#print axioms HardyConvexTravel.affine_inverse_integral

end AvkhadievHardyProblem8
