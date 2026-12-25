module

public import problems.steinerberger_distance_variance.lean.LowDimValues
public import problems.steinerberger_distance_variance.lean.FourChordActual

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction Module
open scoped ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Every ingredient in dimension four, with no supplied shape, kernel, moment,
or chord input. -/
theorem four_dimensional_unitStrict (hd:finrank ℝ E=4) : UnitBallStrict E := by
  apply dimension_four_transfer hd
  obtain ⟨e,he⟩:=exists_ne (0:E4pure)
  let u:=‖e‖⁻¹ • e
  have hu : ‖u‖=1:=by rw [show u=‖e‖⁻¹ • e from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_pos_iff.mpr he).ne']
  exact four_unitStrict_from_chord u hu (FourChordActual.actual_four_sphereChord finrank_euclideanSpace_fin u hu)

/-- Full low-dimensional solution, with the original quantifiers, exact sharp values,
Lebesgue completion, all volumes, and uniqueness up to translation and null sets. -/
theorem steinerberger_low_dimensions (d:ℕ) (h1:1≤d) (h4:d≤4) (hd:finrank ℝ E=d) (v:ℝ) (hv:0<v) :
    ∃ r:ℝ, 0<r ∧ volume (ball (0:E) r) = ENNReal.ofReal v ∧
      IsLebesgueMinimizer (ball (0:E) r) ∧
      normalizedDistanceVariance (ball (0:E) r)=r^2*lowDimUnitBallVariance d ∧
      (∀ S:Set E, volume S=ENNReal.ofReal v →
        (IsLebesgueMinimizer S ↔ ∃ z:E, S =ᵐ[(volume:Measure E)] ball z r)) ∧
      (∀ S:Set E, NullMeasurableSet S volume → volume S=ENNReal.ofReal v →
        ENNReal.ofReal (r^2*lowDimUnitBallVariance d) ≤ extendedNormalizedVariance S ∧
        (extendedNormalizedVariance S=ENNReal.ofReal (r^2*lowDimUnitBallVariance d) ↔
          ∃ z:E,S =ᵐ[(volume:Measure E)] ball z r)) := by
  have : Nontrivial E:=Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  have strict : UnitBallStrict E := by
    interval_cases d
    · exact one_dimensional_unitStrict hd
    · exact two_dimensional_unitStrict hd
    · exact three_dimensional_ball_strict hd
    · exact four_dimensional_unitStrict hd
  obtain ⟨r,hr,hm,opt,H⟩:=full_ball_classification strict v hv
  have val:=exact_low_dim_ball d h1 h4 hd (0:E) r hr
  have Beq := extended_eq_ofReal (S:=ball (0:E) r) (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne (ball_second_finite _ _)
  rw [val] at Beq
  refine ⟨r,hr,hm,opt,val,H,?_⟩
  intro S hs hS
  have Hmin : extendedNormalizedVariance (ball (0:E) r) ≤ extendedNormalizedVariance S :=
    opt.2.2.2 S hs (hS.trans hm.symm)
  refine ⟨Beq ▸ Hmin,?_⟩
  constructor
  · intro eq
    apply (H S hS).mp
    refine ⟨hs,hS.trans_ne (ENNReal.ofReal_pos.mpr hv).ne',hS.trans_ne ENNReal.ofReal_ne_top,?_⟩
    intro T ht hT
    rw [eq,←Beq]
    exact opt.2.2.2 T ht (hT.trans (hS.trans hm.symm))
  · intro shape
    have Hopt := (H S hS).mpr shape
    have HH:=Hopt.2.2.2 (ball (0:E) r) measurableSet_ball.nullMeasurableSet (hm.trans hS.symm)
    exact (le_antisymm HH Hmin).trans Beq

#print axioms four_dimensional_unitStrict
#print axioms steinerberger_low_dimensions
#print axioms exact_low_dim_unit_ball
end DistanceVariance
