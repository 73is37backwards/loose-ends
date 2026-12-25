module

public import problems.steinerberger_distance_variance.lean.PlanarGini
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

noncomputable section
open MeasureTheory Set Real Metric
namespace DistanceVariance.DiskSlice

def B := ball (0:ℂ) 1
def w (x:ℝ) := Real.sqrt (1-x^2)
private lemma slice_iff (x y:ℝ) :
    Complex.measurableEquivRealProd.symm (x,y) ∈ B ↔ y ∈ Ioo (-(w x)) (w x) := by
  have hn := norm_nonneg (Complex.measurableEquivRealProd.symm (x,y))
  have he : ‖Complex.measurableEquivRealProd.symm (x,y)‖^2 = x^2+y^2 := by
    rw [←Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  rw [B, mem_ball,dist_zero_right,mem_Ioo]
  by_cases h : 0 ≤ 1-x^2
  · have hh : (w x)^2=1-x^2 := Real.sq_sqrt h
    have hp : 0 ≤ w x := Real.sqrt_nonneg _
    constructor
    · intro H
      have Hs := sq_lt_sq' (by linarith : -1 < ‖Complex.measurableEquivRealProd.symm (x,y)‖) H
      have Hy : y^2 < (w x)^2 := by linarith only [Hs,hh,he]
      exact (abs_lt.mp (by simpa only [abs_of_nonneg hp] using (sq_lt_sq.mp Hy)))
    · rintro ⟨hl,hr⟩
      have Hs:=sq_lt_sq' hl hr
      nlinarith only [Hs,hh,he,hn]
  · have hneg : 1-x^2 ≤ 0 := (lt_of_not_ge h).le
    simp only [w,Real.sqrt_eq_zero_of_nonpos hneg,neg_zero]
    constructor
    · intro H; have Hs := sq_lt_sq' (by linarith : -1 < ‖Complex.measurableEquivRealProd.symm (x,y)‖) H
      exfalso; nlinarith only [Hs,he,hneg,sq_nonneg y]
    · intro H; linarith [H.1,H.2]

/-- The actual real-coordinate marginal of the planar unit ball (unnormalized area).
Only continuity of the test function is used; its values outside [-1,1] do not matter. -/
theorem real_slice (F : ℝ→ℝ) (hF : Continuous F) :
    (∫ z in B, F (Complex.re z)) = ∫ s:ℝ, (2*w s)*F s := by
  let H := B.indicator (fun z:ℂ=> F z.re)
  have Hmeas : MeasurableSet B := measurableSet_ball
  have Hi : Integrable H volume :=
    (integrable_indicator_iff Hmeas).2 (((hF.comp Complex.continuous_re).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall)
  let M := Complex.measurableEquivRealProd
  have hM : MeasurePreserving M.symm := Complex.volume_preserving_equiv_real_prod.symm
  have Hpi : Integrable (fun p:ℝ×ℝ => H (M.symm p)) (volume.prod volume) :=
    (hM.integrable_comp_emb M.symm.measurableEmbedding).mpr Hi
  have HH := hM.integral_comp M.symm.measurableEmbedding H
  change (∫ p:ℝ×ℝ, H (M.symm p) ∂volume.prod volume) = ∫ z, H z at HH
  rw [integral_prod _ Hpi] at HH
  rw [←integral_indicator Hmeas,←HH]
  apply integral_congr_ae; filter_upwards with x
  have heq : (fun y:ℝ=>H (M.symm (x,y))) = (Ioo (-(w x)) (w x)).indicator (fun _=>F x) := by
    funext y
    by_cases h : y∈Ioo (-(w x)) (w x)
    · rw [indicator_of_mem h]; exact indicator_of_mem ((slice_iff x y).mpr h) _
    · rw [indicator_of_notMem h]; exact indicator_of_notMem (fun H=>h ((slice_iff x y).mp H)) _
  rw [heq, integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (by dsimp [w]; linarith [Real.sqrt_nonneg (1-x^2)])]; ring

#print axioms real_slice
end DistanceVariance.DiskSlice
