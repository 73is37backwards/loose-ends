module

public import problems.steinerberger_distance_variance.lean.CoarseScaling
public import problems.steinerberger_distance_variance.lean.AnnularRigidity
public import problems.steinerberger_distance_variance.lean.HighDimRadius
public import problems.steinerberger_distance_variance.lean.SteinerbergerShape

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimActual
open Set MeasureTheory ProbabilityTheory Metric DistanceVariance.AnnulusMoments BallReduction HighDimRadius
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem band_mass_pos {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    0 < (volume : Measure E) (band a b) := by
  have H := DistanceVariance.AnnulusMoments.band_mass (volume : Measure E) a b ha hab.le
  have H' : 0 < (volume : Measure E).real (band a b) := by
    rw [H]
    exact mul_pos (unitvol_pos _) (sub_pos.mpr (pow_lt_pow_left₀ hab ha (ne_of_gt Module.finrank_pos)))
  exact (ENNReal.toReal_pos_iff.mp H').1

omit [Nontrivial E] in
theorem band_mass_finite (a b : ℝ) : (volume : Measure E) (band a b) < ⊤ :=
  (band_compact a b).measure_lt_top

theorem cond_band_probability {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    IsProbabilityMeasure (cond (volume : Measure E) (band a b)) :=
  cond_isProbabilityMeasure_of_finite (band_mass_pos ha hab).ne' (band_mass_finite a b).ne

theorem cond_band_moment_integrable {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    Integrable (fun x:E => ‖x‖^2) (cond volume (band a b)) :=
  (band_integrable (volume : Measure E) a b 2).smul_measure (ENNReal.inv_ne_top.mpr (band_mass_pos ha hab).ne')

omit [Nontrivial E] in
theorem cond_band_center {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    (∫ x:E, x ∂cond volume (band a b)) = 0 := by
  have hb : 0≤b := ha.trans hab.le
  have H := band_eq_sq (E:=E) a b ha hb
  rw [show band a b = radialBand (E:=E) (a^2) (b^2) from H]
  rw [ProbabilityTheory.cond,integral_smul_measure]
  simp [band_center]

theorem cond_band_lower {a b : ℝ} (ha : 0≤a) (hab : a<b)
    (e:E) (he:‖e‖=1) (hK:∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    (2-(sphereChord e)^2)*a^2 ≤ normalizedDistanceVariance (band a b : Set E) := by
  let S : Set E := band a b
  let μ := cond (volume : Measure E) S
  let _ : IsProbabilityMeasure μ := cond_band_probability ha hab
  have hi := cond_band_moment_integrable (E:=E) ha hab
  have hc := cond_band_center (E:=E) ha hab
  have H := centered_pair_variance μ hi hc
  change normalizedDistanceVariance S = 2*(∫ x:E, ‖x‖^2 ∂μ) - (avgD μ μ)^2 at H
  have H' := normalized_coarse S (band_closed a b).measurableSet
    (band_mass_pos ha hab).ne' (band_mass_finite a b).ne
    (band_integrable volume a b 2) e he hK
  change (avgD μ μ)^2 ≤ (sphereChord e)^2*(∫ x:E, ‖x‖^2 ∂μ) at H'
  have hm : a^2 ≤ ∫ x:E, ‖x‖^2 ∂μ := by
    have Hs : ∀ᵐ x ∂μ, x∈S := by
      exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (band_closed a b).measurableSet)
    have Hm : ∀ᵐ x ∂μ, a^2 ≤ ‖x‖^2 := Hs.mono fun x hx =>
      pow_le_pow_left₀ ha hx.1 2
    simpa using integral_mono_ae (integrable_const (a^2)) hi Hm
  have hk := sub_pos.mpr (sphereChord_sq_lt_two e he)
  rw [H]
  nlinarith only [H',mul_le_mul_of_nonneg_left hm hk.le]

theorem band_equal_unit_ball {a b : ℝ} (ha:0≤a) (hab:a<b)
    (hvol : b^Module.finrank ℝ E-a^Module.finrank ℝ E=1) :
    (volume : Measure E) (band a b) = volume (ball (0:E) 1) := by
  have H := DistanceVariance.AnnulusMoments.band_mass (volume : Measure E) a b ha hab.le
  rw [hvol,mul_one] at H
  apply ENNReal.toReal_eq_toReal_iff' (band_mass_finite a b).ne measure_ball_lt_top.ne |>.mp
  exact H

/-- The parameter family has the same volume as the actual unit ball. -/
theorem parameter_band_mass {d : ℕ} (hd:0<d) (hD:Module.finrank ℝ E=d) {L:ℝ} (hL:0<L) :
    (volume : Measure E) (band (inner d L) (outer d L)) = volume (ball (0:E) 1) := by
  apply band_equal_unit_ball (inner_pos d L).le (inner_lt_outer hd hL)
  rw [hD]
  exact shell_volume_power hd hL

theorem inner_squared_formula {d:ℕ} (hd:0<d) {L:ℝ} (hL:0<L) :
    (inner d L)^2 = (Real.exp L-1)^((-2:ℝ)/(d:ℝ)) := by
  have hp : 0<Real.exp L-1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hL)
  have hz : 0<HighDimRadial.Z L := HighDimRadial.Z_pos hL
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  rw [HighDimRadius.inner,HighDimRadius.radius,outer,mul_pow,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,
    Real.rpow_def_of_pos hp]
  congr 1
  have H : Real.exp L-1 = Real.exp L * HighDimRadial.Z L := by
    unfold HighDimRadial.Z
    rw [mul_sub,mul_one,←Real.exp_add]; simp
  rw [H,Real.log_mul (Real.exp_pos _).ne' hz.ne',Real.log_exp]
  ring

/-- All positive-radius shells with the unit ball volume can be parametrized by L. -/
theorem equal_ball_parameters {a b : ℝ} (ha:0<a) (hab:a<b)
    (hv:(volume : Measure E) (band a b)=volume (ball (0:E) 1)) :
    ∃ L>0, inner (Module.finrank ℝ E) L=a ∧ outer (Module.finrank ℝ E) L=b := by
  have H := DistanceVariance.AnnulusMoments.band_mass (volume : Measure E) a b ha.le hab.le
  rw [measureReal_def,hv,←measureReal_def,←show unitvol (volume : Measure E) = volume.real (ball (0:E) 1) from rfl] at H
  have hβ := unitvol_pos (volume : Measure E)
  apply radius_parameters Module.finrank_pos ha hab
  nlinarith only [H,hβ]

/-- Every minimizing parameter is also minimizing among the whole family of
annuli, not just among perturbations of that particular shell. -/
theorem minimizing_parameter {d : ℕ} (hd:0<d) (hD:Module.finrank ℝ E=d)
    {L : ℝ} (hL:0<L) (hopt:IsLebesgueMinimizer (band (E:=E) (inner d L) (outer d L)))
    {p : ℝ} (hp:0<p) :
    normalizedDistanceVariance (band (E:=E) (inner d L) (outer d L)) ≤
      normalizedDistanceVariance (band (E:=E) (inner d p) (outer d p)) := by
  let S : Set E := band (inner d L) (outer d L)
  let T : Set E := band (inner d p) (outer d p)
  have hm : volume T=volume S := (parameter_band_mass hd hD hp).trans (parameter_band_mass hd hD hL).symm
  have hS : MeasurableSet S := (band_closed _ _).measurableSet
  have hmin := (extended_minimizer_iff S).mp ((lebesgue_minimizer_iff_borel_rep S S hS .rfl).mp hopt)
  exact hmin.2.2.2.2 T (band_closed _ _).measurableSet hm (band_integrable volume _ _ 2)

end DistanceVariance.HighDimActual
#print axioms DistanceVariance.HighDimActual.cond_band_lower
#print axioms DistanceVariance.HighDimActual.band_equal_unit_ball
