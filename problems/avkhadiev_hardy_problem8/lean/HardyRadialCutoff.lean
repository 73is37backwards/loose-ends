module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Filter Topology
open scoped NNReal
namespace HardyRadialCutoff

/-- Cutoff in the logarithmic radial variable. -/
noncomputable def chiLog (L t : ℝ) : ℝ := max 0 (min 1 (2 - |t| / L))

/-- Radius cutoff, with explicit zero value at nonpositive radii. -/
noncomputable def chiRad (L r : ℝ) : ℝ :=
  if 0 < r then chiLog L (Real.log r) else 0

theorem chiLog_nonneg (L t : ℝ) : 0 ≤ chiLog L t := by
  exact le_max_left _ _

theorem chiLog_le_one (L t : ℝ) : chiLog L t ≤ 1 := by
  exact max_le zero_le_one (min_le_left _ _)

theorem chiLog_eq_one {L t : ℝ} (hL : 0 < L) (ht : |t| ≤ L) :
    chiLog L t = 1 := by
  have hh : |t| / L ≤ 1 := (div_le_iff₀ hL).2 (by simpa using ht)
  unfold chiLog
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem chiLog_eq_zero {L t : ℝ} (hL : 0 < L) (ht : 2 * L ≤ |t|) :
    chiLog L t = 0 := by
  have hh : 2 ≤ |t| / L := (le_div_iff₀ hL).2 ht
  unfold chiLog
  rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]

theorem chiLog_transition {L t : ℝ} (hL : 0 < L)
    (ht1 : L ≤ |t|) (ht2 : |t| ≤ 2 * L) :
    chiLog L t = 2 - |t| / L := by
  have hh1 : 1 ≤ |t| / L := (le_div_iff₀ hL).2 (by simpa using ht1)
  have hh2 : |t| / L ≤ 2 := (div_le_iff₀ hL).2 ht2
  unfold chiLog
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem chiLog_lipschitz {L : ℝ} (hL : 0 < L) :
    LipschitzWith (Real.toNNReal (1 / L)) (chiLog L) := by
  have hraw : LipschitzWith (Real.toNNReal (1 / L))
      (fun t : ℝ => 2 - |t| / L) := by
    apply LipschitzWith.of_dist_le'
    intro x y
    simp only [Real.dist_eq]
    calc
      _ = abs (|y| - |x|) / L := by
        rw [show 2 - |x| / L - (2 - |y| / L) = (|y| - |x|) / L by ring,
          abs_div, abs_of_pos hL]
      _ ≤ |y - x| / L :=
        div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) hL.le
      _ = (1 / L) * |x - y| := by rw [abs_sub_comm y x]; ring
  exact (hraw.const_min 1).const_max 0

theorem chiLog_deriv_bound {L t : ℝ} (hL : 0 < L) :
    |deriv (chiLog L) t| ≤ 1 / L := by
  have hh := norm_deriv_le_of_lipschitz (x₀ := t) (chiLog_lipschitz hL)
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / L)] using hh

theorem chiLog_differentiableAt {L t : ℝ} (hL : 0 < L)
    (h1 : |t| ≠ L) (h2 : |t| ≠ 2 * L) :
    DifferentiableAt ℝ (chiLog L) t := by
  have hc : ContinuousAt (fun s : ℝ => |s|) t := continuous_abs.continuousAt
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hh : ∀ᶠ s in 𝓝 t, |s| < L :=
      hc.eventually_lt continuousAt_const hlt
    have he : chiLog L =ᶠ[𝓝 t] (fun _ => 1) :=
      hh.mono fun s hs => chiLog_eq_one hL hs.le
    exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq he).differentiableAt
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · have hlt : ∀ᶠ s in 𝓝 t, L < |s| :=
        continuousAt_const.eventually_lt hc hgt
      have hltOuter : ∀ᶠ s in 𝓝 t, |s| < 2 * L :=
        hc.eventually_lt continuousAt_const hlt2
      have he : chiLog L =ᶠ[𝓝 t] (fun s => 2 - |s| / L) :=
        (hlt.and hltOuter).mono fun s hs => chiLog_transition hL hs.1.le hs.2.le
      have ht0 : t ≠ 0 := by
        intro ht
        rw [ht, abs_zero] at hgt
        linarith
      have hd := (hasDerivAt_const t (2 : ℝ)).sub
        ((hasDerivAt_abs ht0).div_const L)
      exact (hd.congr_of_eventuallyEq he).differentiableAt
    · have hh : ∀ᶠ s in 𝓝 t, 2 * L < |s| :=
        continuousAt_const.eventually_lt hc hgt2
      have he : chiLog L =ᶠ[𝓝 t] (fun _ => 0) :=
        hh.mono fun s hs => chiLog_eq_zero hL hs.le
      exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he).differentiableAt

theorem chiRad_nonneg (L r : ℝ) : 0 ≤ chiRad L r := by
  unfold chiRad
  split_ifs
  · exact chiLog_nonneg _ _
  · exact le_rfl

theorem chiRad_le_one (L r : ℝ) : chiRad L r ≤ 1 := by
  unfold chiRad
  split_ifs
  · exact chiLog_le_one _ _
  · exact zero_le_one

theorem chiRad_eq_one {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (ht : |Real.log r| ≤ L) : chiRad L r = 1 := by
  simp [chiRad, hr, chiLog_eq_one hL ht]

theorem chiRad_eq_zero {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (ht : 2 * L ≤ |Real.log r|) : chiRad L r = 0 := by
  simp [chiRad, hr, chiLog_eq_zero hL ht]

/-- At every positive radius off the four logarithmic breakpoints, the radial
derivative exists and is bounded by the reciprocal radius times 1/L. -/
theorem chiRad_hasDerivAt_bound {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (h1 : |Real.log r| ≠ L) (h2 : |Real.log r| ≠ 2 * L) :
    ∃ d : ℝ, HasDerivAt (chiRad L) d r ∧ |d| ≤ 1 / (L * r) := by
  have hχ := chiLog_differentiableAt hL h1 h2
  have hlog := Real.hasDerivAt_log hr.ne'
  have he : chiRad L =ᶠ[𝓝 r] (fun s => chiLog L (Real.log s)) :=
    (show ∀ᶠ s : ℝ in 𝓝 r, 0 < s from Ioi_mem_nhds hr).mono fun s hs => ite_eq_left hs
  have hd := (hχ.hasDerivAt.comp r hlog).congr_of_eventuallyEq he
  refine ⟨_, hd, ?_⟩
  rw [abs_mul, abs_inv, abs_of_pos hr]
  calc
    _ ≤ (1 / L) * r⁻¹ :=
      mul_le_mul_of_nonneg_right (chiLog_deriv_bound hL) (inv_nonneg.mpr hr.le)
    _ = _ := by ring

/-- Vanishing at small radii, including the origin. -/
theorem chiRad_zero_small {L r : ℝ} (hL : 0 < L)
    (hr : r ≤ Real.exp (-(2 * L))) : chiRad L r = 0 := by
  by_cases hp : 0 < r
  · have hh := (Real.log_le_iff_le_exp hp).2 hr
    apply chiRad_eq_zero hL hp
    rw [abs_of_nonpos (by linarith : Real.log r ≤ 0)]
    linarith
  · simp [chiRad, hp]

/-- Vanishing above the outer radial boundary. -/
theorem chiRad_zero_large {L r : ℝ} (hL : 0 < L)
    (hr : Real.exp (2 * L) ≤ r) : chiRad L r = 0 := by
  have hp : 0 < r := (Real.exp_pos _).trans_le hr
  have hh := (Real.le_log_iff_exp_le hp).2 hr
  apply chiRad_eq_zero hL hp
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log r)]
  linarith

theorem chiRad_continuous {L : ℝ} (hL : 0 < L) :
    Continuous (chiRad L) := by
  apply continuous_iff_continuousAt.2
  intro r
  by_cases hr : 0 < r
  · have he : chiRad L =ᶠ[𝓝 r] (fun s => chiLog L (Real.log s)) :=
      (show ∀ᶠ s : ℝ in 𝓝 r, 0 < s from Ioi_mem_nhds hr).mono
        fun s hs => ite_eq_left hs
    exact ((chiLog_lipschitz hL).continuous.continuousAt.comp
      (Real.continuousAt_log hr.ne')).congr_of_eventuallyEq he
  · have hb : r < Real.exp (-(2 * L)) :=
      (le_of_not_gt hr).trans_lt (Real.exp_pos _)
    have he : chiRad L =ᶠ[𝓝 r] (fun _ => 0) :=
      (show ∀ᶠ s : ℝ in 𝓝 r, s < Real.exp (-(2 * L)) from Iio_mem_nhds hb).mono
        fun s hs => chiRad_zero_small hL hs.le
    exact continuousAt_const.congr_of_eventuallyEq he

theorem chiRad_support {L : ℝ} (hL : 0 < L) :
    Function.support (chiRad L) ⊆ Set.Icc (Real.exp (-(2 * L))) (Real.exp (2 * L)) := by
  intro r hr
  change chiRad L r ≠ 0 at hr
  exact ⟨le_of_not_gt fun h => hr (chiRad_zero_small hL h.le),
    le_of_not_gt fun h => hr (chiRad_zero_large hL h.le)⟩

theorem chiRad_compact_support {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (chiRad L) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (chiRad_support hL)

/-- Chain rule for any differentiable scalar radius map. -/
theorem chiRad_fderiv_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ℝ} (hL : 0 < L) (R : V → ℝ) (x : V)
    (R' : V →L[ℝ] ℝ) (hR : HasFDerivAt R R' x)
    (hR' : ‖R'‖ ≤ 1) (hr : 0 < R x)
    (h1 : |Real.log (R x)| ≠ L) (h2 : |Real.log (R x)| ≠ 2 * L) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (fun y => chiRad L (R y)) D x ∧
      ‖D‖ ≤ 1 / (L * R x) := by
  obtain ⟨d, hd, hdb⟩ := chiRad_hasDerivAt_bound hL hr h1 h2
  refine ⟨d • R', hd.comp_hasFDerivAt x hR, ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left hR' (abs_nonneg _)
    _ = |d| := mul_one _
    _ ≤ _ := hdb

/-- In a real inner-product space, the radius norm is differentiable at every
nonzero point and its derivative is bounded by one. -/
theorem chiRad_norm_fderiv_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : ℝ} (hL : 0 < L) (x : V) (hx : x ≠ 0)
    (h1 : |Real.log ‖x‖| ≠ L) (h2 : |Real.log ‖x‖| ≠ 2 * L) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (fun y => chiRad L ‖y‖) D x ∧
      ‖D‖ ≤ 1 / (L * ‖x‖) := by
  have hn : DifferentiableAt ℝ (fun y : V => ‖y‖) x :=
    (contDiffAt_norm ℝ hx (n := 1)).differentiableAt (by decide)
  apply chiRad_fderiv_bound hL (fun y : V => ‖y‖) x _ hn.hasFDerivAt
  · simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
      (lipschitzWith_one_norm : LipschitzWith 1 (fun y : V => ‖y‖)))
  · exact norm_pos_iff.mpr hx
  · exact h1
  · exact h2

theorem chiRad_norm_compact_support {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (fun y : V => chiRad L ‖y‖) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : V) (Real.exp (2 * L)))
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (chiRad_support hL hy).2

end HardyRadialCutoff

#print axioms HardyRadialCutoff.chiLog_nonneg
#print axioms HardyRadialCutoff.chiLog_le_one
#print axioms HardyRadialCutoff.chiLog_eq_one
#print axioms HardyRadialCutoff.chiLog_eq_zero
#print axioms HardyRadialCutoff.chiLog_transition
#print axioms HardyRadialCutoff.chiLog_lipschitz
#print axioms HardyRadialCutoff.chiLog_deriv_bound
#print axioms HardyRadialCutoff.chiLog_differentiableAt
#print axioms HardyRadialCutoff.chiRad_nonneg
#print axioms HardyRadialCutoff.chiRad_le_one
#print axioms HardyRadialCutoff.chiRad_eq_one
#print axioms HardyRadialCutoff.chiRad_eq_zero
#print axioms HardyRadialCutoff.chiRad_hasDerivAt_bound

#print axioms HardyRadialCutoff.chiRad_zero_small
#print axioms HardyRadialCutoff.chiRad_zero_large
#print axioms HardyRadialCutoff.chiRad_continuous
#print axioms HardyRadialCutoff.chiRad_support
#print axioms HardyRadialCutoff.chiRad_compact_support
#print axioms HardyRadialCutoff.chiRad_fderiv_bound
#print axioms HardyRadialCutoff.chiRad_norm_fderiv_bound
#print axioms HardyRadialCutoff.chiRad_norm_compact_support

end AvkhadievHardyProblem8
