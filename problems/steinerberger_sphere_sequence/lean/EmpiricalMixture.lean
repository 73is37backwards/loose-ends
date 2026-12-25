module

public import problems.steinerberger_sphere_sequence.lean.SphereDigital
public import problems.steinerberger_sphere_sequence.lean.IntervalEnergy
public import problems.steinerberger_sphere_sequence.lean.EnergySum
public import problems.steinerberger_sphere_sequence.lean.ChartPointwise

@[expose] public section


noncomputable section
namespace SphereSequence
open MeasureTheory Set Metric
open scoped ENNReal NNReal BigOperators
open GridCells

/-- Each cell contains exactly four actual parameters of an aligned block. -/
def sampleProb (l m : ℕ) (i : CellIdx (2^m)) : Measure (ℝ×ℝ) :=
  (1/4 : ℝ≥0) • ∑ k ∈ GridDigital.samples l m i,
    Measure.dirac (parameterReal (l*4^(m+1)+k))

instance sampleProb_probability (l m : ℕ) (i : CellIdx (2^m)) : IsProbabilityMeasure (sampleProb l m i) := by
  rw [isProbabilityMeasure_iff]
  simp [sampleProb,GridDigital.samples_card, ENNReal.smul_def]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem sampleProb_support (l m : ℕ) (i : CellIdx (2^m)) :
    ∀ᵐ p ∂sampleProb l m i, p∈cell (2^m) i := by
  apply (ae_iff.mpr)
  unfold sampleProb
  rw [smul_apply]
  have H : (∑ k ∈ GridDigital.samples l m i,
    Measure.dirac (parameterReal (l*4^(m+1)+k))) {p|p∉cell (2^m) i}=0 := by
    simp only [sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hp := ((GridDigital.mem_samples l m k i).mp hk).2
    change Measure.dirac (parameterReal (l*4^(m+1)+k)) (cell (2^m) i)ᶜ = 0
    rw [Measure.dirac_apply' _ (cell_measurable _ _).compl]
    simp [hp]
  rw [H,smul_zero]

theorem sampleProb_closed_support (l m : ℕ) (i : CellIdx (2^m)) :
    ∀ᵐ p ∂sampleProb l m i, p∈closedCell (2^m) i :=
  (sampleProb_support l m i).mono fun _ hp => cell_subset_closed _ _ hp

def cellWeight (n : ℕ) : ℝ≥0 := ⟨(mesh n)^2/6, by positivity⟩

theorem cellWeight_coeff (m : ℕ) :
    cellWeight (2^m)*(1/4:ℝ≥0) = ((6*4^(m+1):ℕ):ℝ≥0)⁻¹ := by
  apply NNReal.coe_injective
  change (mesh (2^m))^2/6 * (1/4:ℝ) = (((6*4^(m+1):ℕ):ℝ))⁻¹
  unfold mesh
  push_cast
  have hp : (2:ℝ)^m≠0 := by positivity
  have he : (4:ℝ)^m=((2:ℝ)^m)^2 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  rw [show (4:ℝ)^(m+1)=4*((2:ℝ)^m)^2 by rw [pow_succ,he]; ring]
  field_simp [hp]

theorem chartPoint_eq_chartSphere (j : Fin 6) : chartPoint j = chartSphere j := by
  funext p
  apply Subtype.ext
  rfl

theorem sampleProb_map (l m : ℕ) (i : CellIdx (2^m)) (j : Fin 6) :
    (sampleProb l m i).map (chartSphere j) =
       (1/4:ℝ≥0) • ∑ k ∈ GridDigital.samples l m i,
          Measure.dirac (chartPoint j (parameterReal (l*4^(m+1)+k))) := by
  unfold sampleProb
  have hm := chartSphere_measurable j
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_finset_sum hm.aemeasurable]
  simp_rw [Measure.map_dirac' hm, ←chartPoint_eq_chartSphere]

/-- The probability counting law of the aligned spherical block is exactly
the equal-area weighted mixture of its normalized per-cell empirical laws. -/
theorem empirical_mixture (l m : ℕ) :
    (((6*4^(m+1):ℕ):ℝ≥0)⁻¹ • intervalCounting point (6*(l*4^(m+1))) (6*4^(m+1))) =
      ∑ i : SphereCellIdx (2^m), cellWeight (2^m) • (sampleProb l m i.2).map (chartSphere i.1) := by
  unfold intervalCounting counting
  rw [sum_sphere_cells l m Measure.dirac]
  simp_rw [sampleProb_map,smul_smul,cellWeight_coeff,Finset.smul_sum]

end SphereSequence

#print axioms SphereSequence.sampleProb_probability
#print axioms SphereSequence.empirical_mixture
