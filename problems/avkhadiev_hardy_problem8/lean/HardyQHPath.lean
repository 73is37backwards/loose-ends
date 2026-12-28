module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Filter Set MeasureTheory intervalIntegral Topology
namespace HardyQHPath

/-- Density of quasihyperbolic length along a scalar clearance function h. -/
noncomputable def qhDensity (h speed : ℝ → ℝ) (t : ℝ) : ℝ := speed t / h t

noncomputable def qhLength (h speed : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, qhDensity h speed t

/-- A logarithmic derivative is controlled by speed/clearance. -/
theorem log_derivative_bound {h : ℝ → ℝ} {t dh speed : ℝ}
    (hder : HasDerivAt h dh t) (hpos : 0 < h t) (hbound : |dh| ≤ speed) :
    HasDerivAt (fun x => Real.log (h x)) (dh / h t) t ∧
      |dh / h t| ≤ speed / h t := by
  refine ⟨hder.log hpos.ne', ?_⟩
  rw [abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hbound hpos.le

/-- Log is Lipschitz with constant 1/c on the positive ray [c,∞). -/
theorem log_lipschitz_on {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith (Real.toNNReal (1 / c)) Real.log (Ici c) := by
  apply (convex_Ici c).lipschitzOnWith_of_nnNorm_deriv_le
  · intro x hx
    exact (Real.hasDerivAt_log (hc.trans_le hx).ne').differentiableAt
  · intro x hx
    change c ≤ x at hx
    have hx0 : 0 < x := hc.trans_le hx
    change (‖deriv Real.log x‖ : ℝ) ≤ (Real.toNNReal (1 / c) : ℝ)
    rw [Real.deriv_log, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0),
      Real.coe_toNNReal _ (by positivity)]
    rw [one_div]
    exact inv_anti₀ hc hx

/-- Positive absolutely continuous functions on a compact interval have
absolutely continuous logarithms. A uniform positive lower bound is obtained
from continuity and compactness, not assumed as an additional hypothesis. -/
theorem positive_log_ac {h : ℝ → ℝ} {a b : ℝ}
    (hAC : AbsolutelyContinuousOnInterval h a b)
    (hpos : ∀ t ∈ uIcc a b, 0 < h t) :
    AbsolutelyContinuousOnInterval (fun t => Real.log (h t)) a b := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_uIcc.exists_isMinOn
    (by exact ⟨a, by simp⟩) hAC.continuousOn
  have hc := hpos t₀ ht₀
  exact (log_lipschitz_on hc).comp_absolutelyContinuousOnInterval
    (fun t ht => hmin ht) hAC

/-- Positive clearance converts integrable speed to integrable k-density. -/
theorem qh_density_integrable {h speed : ℝ → ℝ} {a b : ℝ}
    (hAC : AbsolutelyContinuousOnInterval h a b)
    (hpos : ∀ t ∈ uIcc a b, 0 < h t)
    (hSpeed : IntervalIntegrable speed volume a b) :
    IntervalIntegrable (qhDensity h speed) volume a b := by
  unfold qhDensity
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    hSpeed.mul_continuousOn (hAC.continuousOn.inv₀ (fun t ht => (hpos t ht).ne'))

/-- Absolute log-clearance change is bounded by the quasihyperbolic length.
This uses the almost-everywhere FTC for absolutely continuous functions. -/
theorem qh_log_distance_bound {h speed : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval h a b)
    (hpos : ∀ t ∈ Icc a b, 0 < h t)
    (hSpeed : IntervalIntegrable speed volume a b)
    (hDer : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv h t| ≤ speed t) :
    |Real.log (h b / h a)| ≤ qhLength h speed a b := by
  have hpos' : ∀ t ∈ uIcc a b, 0 < h t := by simpa [uIcc_of_le hab] using hpos
  have hlogAC := positive_log_ac hAC hpos'
  have hqint := qh_density_integrable hAC hpos' hSpeed
  have hdiff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ h t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    simpa [uIcc_of_le hab] using hAC.ae_differentiableAt
  have hlogDer : ∀ᵐ t ∂volume.restrict (Icc a b),
      |deriv (fun x => Real.log (h x)) t| ≤ qhDensity h speed t := by
    filter_upwards [hdiff, hDer, ae_restrict_mem measurableSet_Icc] with t hd hD ht
    have hh := log_derivative_bound hd.hasDerivAt (hpos t ht) hD
    rw [hh.1.deriv]
    exact hh.2
  have ha0 := hpos a ⟨le_rfl, hab⟩
  have hb0 := hpos b ⟨hab, le_rfl⟩
  rw [Real.log_div hb0.ne' ha0.ne', ← hlogAC.integral_deriv_eq_sub]
  exact (abs_integral_le_integral_abs hab).trans
    (integral_mono_ae_restrict hab hlogAC.intervalIntegrable_deriv.abs hqint hlogDer)

/-- Exponential two-sided clearance comparison along an AC scalar path. -/
theorem qh_clearance_bounds {h speed : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval h a b)
    (hpos : ∀ t ∈ Icc a b, 0 < h t)
    (hSpeed : IntervalIntegrable speed volume a b)
    (hDer : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv h t| ≤ speed t) :
    h a * Real.exp (-qhLength h speed a b) ≤ h b ∧
      h b ≤ h a * Real.exp (qhLength h speed a b) := by
  have ha0 := hpos a ⟨le_rfl, hab⟩
  have hb0 := hpos b ⟨hab, le_rfl⟩
  have hh := abs_le.mp (qh_log_distance_bound hab hAC hpos hSpeed hDer)
  have hlo := (Real.le_log_iff_exp_le (div_pos hb0 ha0)).mp hh.1
  have hup := (Real.log_le_iff_le_exp (div_pos hb0 ha0)).mp hh.2
  exact ⟨by simpa [mul_comm] using (le_div_iff₀ ha0).mp hlo,
    by simpa [mul_comm] using (div_le_iff₀ ha0).mp hup⟩

/-- Exp is Lipschitz with constant exp C on (-∞,C]. -/
theorem exp_lipschitz_on (C : ℝ) :
    LipschitzOnWith (Real.toNNReal (Real.exp C)) Real.exp (Iic C) := by
  apply (convex_Iic C).lipschitzOnWith_of_nnNorm_deriv_le
  · intro x _
    exact (Real.hasDerivAt_exp x).differentiableAt
  · intro x hx
    change (‖deriv Real.exp x‖ : ℝ) ≤ (Real.toNNReal (Real.exp C) : ℝ)
    rw [(Real.hasDerivAt_exp x).deriv, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact Real.exp_monotone hx

/-- Exponentiating an absolutely continuous scalar function on a compact
interval preserves absolute continuity. -/
theorem exp_ac {K : ℝ → ℝ} {a b : ℝ}
    (hAC : AbsolutelyContinuousOnInterval K a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (K t)) a b := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_uIcc.exists_isMaxOn
    (by exact ⟨a, by simp⟩) hAC.continuousOn
  exact (exp_lipschitz_on (K t₀)).comp_absolutelyContinuousOnInterval
    (fun t ht => hmax ht) hAC

/-- Euclidean path length bound from quasihyperbolic length. The accumulated
k-length K(t) is defined by the actual integral; its AC and almost-everywhere
derivative come from the Lebesgue FTC. The speed is only required integrable
and to bound the absolute derivative of the positive clearance. -/
theorem qh_euclidean_length_bound {h speed : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval h a b)
    (hpos : ∀ t ∈ Icc a b, 0 < h t)
    (hSpeed : IntervalIntegrable speed volume a b)
    (hDer : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv h t| ≤ speed t) :
    (∫ t in a..b, speed t) ≤ h a * (Real.exp (qhLength h speed a b) - 1) := by
  have hpos' : ∀ t ∈ uIcc a b, 0 < h t := by simpa [uIcc_of_le hab] using hpos
  let K := qhLength h speed a
  have hqInt := qh_density_integrable hAC hpos' hSpeed
  have hKAC : AbsolutelyContinuousOnInterval K a b :=
    hqInt.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hExpAC := exp_ac hKAC
  have hupper (t : ℝ) (ht : t ∈ Icc a b) : h t ≤ h a * Real.exp (K t) := by
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl ht.2
    have hsub' : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hdsub : ∀ᵐ u ∂volume.restrict (Icc a t), |deriv h u| ≤ speed u :=
      hDer.filter_mono (ae_mono (Measure.restrict_mono hsub' le_rfl))
    exact (qh_clearance_bounds ht.1 (hAC.mono hsub) (fun u hu => hpos u (hsub' hu))
      (hSpeed.mono_set hsub) hdsub).2
  have hKDer : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt K (qhDensity h speed t) t := by
    filter_upwards [hqInt.ae_hasDerivAt_integral] with t ht ht'
    exact ht ht' a (by simp)
  have hExpDer : ∀ᵐ t, t ∈ uIcc a b →
      deriv (fun x => Real.exp (K x)) t = Real.exp (K t) * qhDensity h speed t := by
    filter_upwards [hKDer] with t ht ht'
    exact (ht ht').exp.deriv
  have hExpKInt : IntervalIntegrable (fun t => Real.exp (K t) * qhDensity h speed t) volume a b :=
    hqInt.continuousOn_mul (Real.continuous_exp.continuousOn.comp hKAC.continuousOn (mapsTo_univ _ _))
  have hExpIntegral :
      (∫ t in a..b, Real.exp (K t) * qhDensity h speed t) = Real.exp (K b) - 1 := by
    have heq : (∫ t in a..b, deriv (fun x => Real.exp (K x)) t) =
        ∫ t in a..b, Real.exp (K t) * qhDensity h speed t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hExpDer] with t ht ht'
      exact ht (uIoc_subset_uIcc ht')
    rw [← heq, hExpAC.integral_deriv_eq_sub]
    have hKa : K a = 0 := by simp [K, qhLength]
    rw [hKa, Real.exp_zero]
  have hpoint : ∀ᵐ t ∂volume.restrict (Icc a b),
      speed t ≤ h a * (Real.exp (K t) * qhDensity h speed t) := by
    filter_upwards [hDer, ae_restrict_mem measurableSet_Icc] with t hd ht
    have hq0 : 0 ≤ qhDensity h speed t :=
      div_nonneg ((abs_nonneg _).trans hd) (hpos t ht).le
    have hh := mul_le_mul_of_nonneg_right (hupper t ht) hq0
    have hidentity : h t * qhDensity h speed t = speed t := by
      unfold qhDensity
      field_simp [(hpos t ht).ne']
    rw [hidentity, mul_assoc] at hh
    exact hh
  calc
    _ ≤ ∫ t in a..b, h a * (Real.exp (K t) * qhDensity h speed t) :=
      integral_mono_ae_restrict hab hSpeed (hExpKInt.const_mul (h a)) hpoint
    _ = _ := by rw [intervalIntegral.integral_const_mul, hExpIntegral]

/-- Clearance in the ball of relative radius α: the 1-Lipschitz property is
sufficient, and no differentiability of the distance function is needed. -/
theorem relative_ball_clearance {X : Type*} [PseudoMetricSpace X]
    (d : X → ℝ) (hd : LipschitzWith 1 d) (x y : X) (alpha : ℝ)
    (hball : dist y x ≤ alpha * d x) :
    (1 - alpha) * d x ≤ d y ∧ d y ≤ (1 + alpha) * d x := by
  have hh := hd.dist_le_mul y x
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hh
  have hb := abs_le.mp (hh.trans hball)
  constructor <;> nlinarith [hb.1, hb.2]

/-- A 1-Lipschitz scalar distance function need not be differentiable at the
curve point. Whenever the curve and its scalar composition have derivatives,
comparison of their secant slopes gives the required derivative norm bound. -/
theorem lipschitz_comp_deriv_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : V → ℝ) (hd : LipschitzWith 1 d) {gamma : ℝ → V}
    {t dh : ℝ} {dg : V}
    (hgamma : HasDerivAt gamma dg t)
    (hcomp : HasDerivAt (fun s => d (gamma s)) dh t) :
    |dh| ≤ ‖dg‖ := by
  have hh : ∀ s : ℝ, ‖slope (fun u => d (gamma u)) t s‖ ≤ ‖slope gamma t s‖ := by
    intro s
    simp only [slope_def_module, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := hd.dist_le_mul (gamma s) (gamma t)
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using h
  have hlim := le_of_tendsto_of_tendsto' hcomp.tendsto_slope.norm hgamma.tendsto_slope.norm hh
  simpa only [Real.norm_eq_abs] using hlim

/-- Absolutely continuous curves give absolutely continuous scalar clearance
and an a.e. derivative bound by the curve speed. Differentiability of the
possibly vector-valued curve is explicit; scalar differentiability follows
from the actual AC theorem. -/
theorem curve_clearance_ac
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : V → ℝ) (hd : LipschitzWith 1 d) (gamma : ℝ → V) {a b : ℝ}
    (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval gamma a b)
    (hdiff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ gamma t) :
    AbsolutelyContinuousOnInterval (fun t => d (gamma t)) a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        |deriv (fun s => d (gamma s)) t| ≤ ‖deriv gamma t‖) := by
  have hc : AbsolutelyContinuousOnInterval (fun t => d (gamma t)) a b :=
    hd.comp_absolutelyContinuousOnInterval hAC
  refine ⟨hc, ?_⟩
  have hdiffc : ∀ᵐ t ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ (fun s => d (gamma s)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    simpa [uIcc_of_le hab] using hc.ae_differentiableAt
  filter_upwards [hdiff, hdiffc] with t hg hc'
  exact lipschitz_comp_deriv_bound d hd hg.hasDerivAt hc'.hasDerivAt

/-- Actual endpoint displacement is at most integrated curve speed.
Use the distance to the initial point as a scalar 1-Lipschitz composition;
its absolute continuity and derivative bound follow from the previous lemma. -/
theorem curve_displacement_le_integrated_speed
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (gamma : ℝ → V) {a b : ℝ} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval gamma a b)
    (hdiff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ gamma t)
    (hSpeed : IntervalIntegrable (fun t => ‖deriv gamma t‖) volume a b) :
    dist (gamma b) (gamma a) ≤ ∫ t in a..b, ‖deriv gamma t‖ := by
  have h := curve_clearance_ac (fun y : V => dist y (gamma a))
    (LipschitzWith.dist_left _) gamma hab hAC hdiff
  have hmono : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (fun s => dist (gamma s) (gamma a)) t ≤ ‖deriv gamma t‖ :=
    h.2.mono fun _ ht => (le_abs_self _).trans ht
  have hh := integral_mono_ae_restrict hab h.1.intervalIntegrable_deriv hSpeed hmono
  simpa only [h.1.integral_deriv_eq_sub, dist_self, sub_zero] using hh

/-- Pairwise clearance and displacement estimates for an actual AC curve,
using its positive 1-Lipschitz clearance and integrated speed. The vector
curve's a.e. differentiability and integrability of its speed are explicit. -/
theorem qh_curve_endpoint_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : V → ℝ) (hd : LipschitzWith 1 d) (gamma : ℝ → V) {a b : ℝ}
    (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval gamma a b)
    (hdiff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ gamma t)
    (hSpeed : IntervalIntegrable (fun t => ‖deriv gamma t‖) volume a b)
    (hpos : ∀ t ∈ Icc a b, 0 < d (gamma t)) :
    let k := qhLength (fun t => d (gamma t)) (fun t => ‖deriv gamma t‖) a b
    d (gamma a) * Real.exp (-k) ≤ d (gamma b) ∧
    d (gamma b) ≤ d (gamma a) * Real.exp k ∧
    dist (gamma b) (gamma a) ≤ d (gamma a) * (Real.exp k - 1) := by
  have h := curve_clearance_ac d hd gamma hab hAC hdiff
  have hdists := qh_clearance_bounds hab h.1 hpos hSpeed h.2
  exact ⟨hdists.1, hdists.2,
    (curve_displacement_le_integrated_speed gamma hab hAC hdiff hSpeed).trans
      (qh_euclidean_length_bound hab h.1 hpos hSpeed h.2)⟩

/-- Actual distance-to-closed-complement version of the path comparison.
No assumptions on the regularity of the closed complement are needed. -/
theorem qh_complement_curve_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Set V) (hF : IsClosed F) (hFne : F.Nonempty)
    (gamma : ℝ → V) {a b : ℝ}
    (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval gamma a b)
    (hdiff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ gamma t)
    (hSpeed : IntervalIntegrable (fun t => ‖deriv gamma t‖) volume a b)
    (havoid : ∀ t ∈ Icc a b, gamma t ∉ F) :
    let k := qhLength (fun t => Metric.infDist (gamma t) F) (fun t => ‖deriv gamma t‖) a b
    Metric.infDist (gamma a) F * Real.exp (-k) ≤ Metric.infDist (gamma b) F ∧
    Metric.infDist (gamma b) F ≤ Metric.infDist (gamma a) F * Real.exp k ∧
    dist (gamma b) (gamma a) ≤ Metric.infDist (gamma a) F * (Real.exp k - 1) := by
  exact qh_curve_endpoint_bounds (fun x => Metric.infDist x F)
    (Metric.lipschitz_infDist_pt F) gamma hab hAC hdiff hSpeed
    (fun t ht => (hF.notMem_iff_infDist_pos hFne).mp (havoid t ht))

/-- The relative-radius ball around an interior point avoids the actual closed
complement, with both upper and lower clearances as used in ball smoothing. -/
theorem relative_complement_ball_clearance
    {X : Type*} [MetricSpace X] (F : Set X) (hF : IsClosed F) (hFne : F.Nonempty)
    (x y : X) (hx : x ∉ F) (alpha : ℝ) (halpha : alpha < 1)
    (hball : dist y x ≤ alpha * Metric.infDist x F) :
    y ∉ F ∧ (1 - alpha) * Metric.infDist x F ≤ Metric.infDist y F ∧
      Metric.infDist y F ≤ (1 + alpha) * Metric.infDist x F := by
  have hh := relative_ball_clearance (fun z => Metric.infDist z F)
    (Metric.lipschitz_infDist_pt F) x y alpha hball
  have hx0 := (hF.notMem_iff_infDist_pos hFne).mp hx
  have hy0 : 0 < Metric.infDist y F :=
    (mul_pos (sub_pos.mpr halpha) hx0).trans_le hh.1
  exact ⟨(hF.notMem_iff_infDist_pos hFne).mpr hy0, hh.1, hh.2⟩

end HardyQHPath

#print axioms HardyQHPath.log_derivative_bound
#print axioms HardyQHPath.log_lipschitz_on
#print axioms HardyQHPath.positive_log_ac
#print axioms HardyQHPath.qh_density_integrable
#print axioms HardyQHPath.qh_log_distance_bound
#print axioms HardyQHPath.qh_clearance_bounds
#print axioms HardyQHPath.exp_lipschitz_on
#print axioms HardyQHPath.exp_ac
#print axioms HardyQHPath.qh_euclidean_length_bound
#print axioms HardyQHPath.relative_ball_clearance

#print axioms HardyQHPath.lipschitz_comp_deriv_bound
#print axioms HardyQHPath.curve_clearance_ac
#print axioms HardyQHPath.curve_displacement_le_integrated_speed
#print axioms HardyQHPath.qh_curve_endpoint_bounds

#print axioms HardyQHPath.qh_complement_curve_bounds
#print axioms HardyQHPath.relative_complement_ball_clearance

end AvkhadievHardyProblem8
