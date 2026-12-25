module

public import problems.steinerberger_sphere_sequence.lean.SpherePowerNegative
public import problems.steinerberger_sphere_sequence.lean.BlockCount

@[expose] public section


noncomputable section
namespace SphereSequence
open Set MeasureTheory Metric
open scoped ENNReal NNReal BigOperators

section Generic
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X]

theorem cross_sum_left {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (μ : ι → Measure X) (ν : Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] (s : Finset ι) :
    crossEnergy a (∑ i ∈ s, μ i) ν = ∑ i ∈ s, crossEnergy a (μ i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crossEnergy]
  | insert i s hi ih => rw [Finset.sum_insert hi,cross_add_left a ha,ih,Finset.sum_insert hi]

theorem cross_sum_right {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (μ : Measure X) (ν : ι → Measure X)
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (ν i)] (s : Finset ι) :
    crossEnergy a μ (∑ i ∈ s, ν i) = ∑ i ∈ s, crossEnergy a μ (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crossEnergy]
  | insert i s hi ih => rw [Finset.sum_insert hi,cross_add_right a ha,ih,Finset.sum_insert hi]

theorem mixed_sum_left {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (μ ν : ι → Measure X) (μ' ν' : Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] (s : Finset ι) :
    mixedEnergy a (∑ i ∈ s, μ i) (∑ i ∈ s, ν i) μ' ν' =
      ∑ i ∈ s, mixedEnergy a (μ i) (ν i) μ' ν' := by
  unfold mixedEnergy
  simp only [cross_sum_left a ha,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem mixed_sum_right {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (μ ν : Measure X) (μ' ν' : ι → Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [∀ i, IsFiniteMeasure (μ' i)] [∀ i, IsFiniteMeasure (ν' i)] (s : Finset ι) :
    mixedEnergy a μ ν (∑ i ∈ s, μ' i) (∑ i ∈ s, ν' i) =
      ∑ i ∈ s, mixedEnergy a μ ν (μ' i) (ν' i) := by
  unfold mixedEnergy
  simp only [cross_sum_right a ha,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem mixed_sum_sum {ι κ : Type*} (a : ℝ) (ha : 0 ≤ a)
    (μ ν : ι → Measure X) (μ' ν' : κ → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    [∀ i, IsFiniteMeasure (μ' i)] [∀ i, IsFiniteMeasure (ν' i)]
    (s : Finset ι) (t : Finset κ) :
    mixedEnergy a (∑ i ∈ s, μ i) (∑ i ∈ s, ν i) (∑ j ∈ t, μ' j) (∑ j ∈ t, ν' j) =
      ∑ i ∈ s, ∑ j ∈ t, mixedEnergy a (μ i) (ν i) (μ' j) (ν' j) := by
  rw [mixed_sum_left a ha]
  simp_rw [mixed_sum_right a ha]

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem mixed_smul_both (a : ℝ) (w v : ℝ≥0) (μ ν μ' ν' : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] :
    mixedEnergy a (w • μ) (w • ν) (v • μ') (v • ν') =
      (w:ℝ)*(v:ℝ)*mixedEnergy a μ ν μ' ν' := by
  rw [mixed_smul,mixed_symm a μ ν,mixed_smul,mixed_symm a μ' ν' μ ν]
  ring

theorem mixed_weighted_sum {ι κ : Type*} (a : ℝ) (ha : 0 ≤ a) (w v : ℝ≥0)
    (μ ν : ι → Measure X) (μ' ν' : κ → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    [∀ i, IsFiniteMeasure (μ' i)] [∀ i, IsFiniteMeasure (ν' i)]
    (s : Finset ι) (t : Finset κ) :
    mixedEnergy a (∑ i ∈ s, w • μ i) (∑ i ∈ s, w • ν i)
      (∑ j ∈ t, v • μ' j) (∑ j ∈ t, v • ν' j) =
      (w:ℝ)*(v:ℝ)*(∑ i ∈ s, ∑ j ∈ t, mixedEnergy a (μ i) (ν i) (μ' j) (ν' j)) := by
  simp only [← Finset.smul_sum, mixed_smul_both, mixed_sum_sum a ha]

theorem mixed_weighted_sum_ennreal {ι κ : Type*} (a : ℝ) (ha : 0 ≤ a) (w v : ℝ≥0∞)
    (hw : w ≠ ⊤) (hv : v ≠ ⊤)
    (μ ν : ι → Measure X) (μ' ν' : κ → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    [∀ i, IsFiniteMeasure (μ' i)] [∀ i, IsFiniteMeasure (ν' i)]
    (s : Finset ι) (t : Finset κ) :
    mixedEnergy a (∑ i ∈ s, w • μ i) (∑ i ∈ s, w • ν i)
      (∑ j ∈ t, v • μ' j) (∑ j ∈ t, v • ν' j) =
      w.toReal*v.toReal*(∑ i ∈ s, ∑ j ∈ t, mixedEnergy a (μ i) (ν i) (μ' j) (ν' j)) := by
  have H := mixed_weighted_sum a ha w.toNNReal v.toNNReal μ ν μ' ν' s t
  simpa only [ENNReal.smul_def, ENNReal.coe_toNNReal hw, ENNReal.coe_toNNReal hv, ENNReal.coe_toNNReal_eq_toReal] using H

theorem defect_le_weighted_abs_sum {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (w : ℝ≥0)
    (μ ν : ι → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] (s : Finset ι) :
    defect a (∑ i ∈ s, w • μ i) (∑ i ∈ s, w • ν i) ≤
      (w:ℝ)^2 * (∑ i ∈ s, ∑ j ∈ s, |mixedEnergy a (μ i) (ν i) (μ j) (ν j)|) := by
  unfold defect
  rw [mixed_weighted_sum a ha]
  rw [←pow_two, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => neg_le_abs _

/-- Each cell has the same positive mass w: the full defect is bounded by the
sum of the absolute weighted cell interactions. -/
theorem defect_le_weighted_abs_cells {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 ≤ a) (w : ℝ≥0)
    (μ ν : ι → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    defect a (∑ i, w • μ i) (∑ i, w • ν i) ≤
      ∑ i, ∑ j, |(w:ℝ)^2 * mixedEnergy a (μ i) (ν i) (μ j) (ν j)| := by
  have H := defect_le_weighted_abs_sum a ha w μ ν Finset.univ
  simpa only [abs_mul,abs_of_nonneg (sq_nonneg (w:ℝ)),Finset.mul_sum] using H

end Generic

/-- The probability normalization used by the chart-bound argument equals the
inverse-total-mass normalization used by the geometric energy. -/
theorem sigma_eq_sphereProb : sigma = BlockCount.sphereProb E3 := by
  unfold sigma BlockCount.sphereProb
  congr 1
  have h := DistanceVariance.Height3.three_sphere_mass (E:=E3) (by simp [E3])
  rw [measureReal_def] at h
  have hfin : (volume : Measure E3).toSphere univ ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin,h,ENNReal.ofReal_inv_of_pos (by positivity)]

theorem sigma_cap (x : Sphere3) {r : ℝ} (hr : 0 ≤ r) :
    sigma.real (closedBall x r) ≤ r^2/4 := by
  rw [sigma_eq_sphereProb]
  exact BlockCount.sphere_cap_upper E3 (by simp [E3]) x hr

end SphereSequence

#print axioms SphereSequence.mixed_weighted_sum
#print axioms SphereSequence.defect_le_weighted_abs_cells
#print axioms SphereSequence.sigma_cap
