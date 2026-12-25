module

public import problems.steinerberger_sphere_sequence.lean.GridReflection
public import problems.steinerberger_sphere_sequence.lean.CellReflection
public import problems.steinerberger_sphere_sequence.lean.ChartCellBound
public import problems.steinerberger_sphere_sequence.lean.EnergySum
public import problems.steinerberger_sphere_sequence.lean.IntervalEnergy

@[expose] public section


noncomputable section
namespace SphereSequence
open MeasureTheory Set Metric
open scoped ENNReal NNReal BigOperators
open GridCells

/-- Actual normalized empirical measures on every nontrivial aligned block
have optimal energy defect. No geometric or combinatorial premise remains. -/
theorem normalized_block_bound (a : ℝ) (ha : 0<a) (ha2 : a<2) :
    ∃ Q : ℝ, 0≤Q ∧ ∀ l m : ℕ, 1≤m →
      defect a (((6*4^m:ℕ):ℝ≥0)⁻¹ • intervalCounting point (6*(l*4^m)) (6*4^m)) sigma
        ≤ Q*(2/(2:ℝ)^m)^(2+a) := by
  obtain ⟨L,C,hL,hC,hLip,hpair⟩ := chart_weighted_pair_bound a ha
  have hL0 : 0≤L := by linarith
  have hR : 0<16*L := by linarith
  let Q := BlockCount.boundConstant L (16*L) C a
  have hq : (2:ℝ)^(a-2)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hQ : 0≤Q := by
    unfold Q BlockCount.boundConstant
    have hz : 0<1-(2:ℝ)^(a-2) := by linarith
    positivity
  refine ⟨Q,hQ,?_⟩
  intro l m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  let n : ℕ := 2^k
  have hn : 0<n := by dsimp [n]; positivity
  let w := cellWeight n
  let μ : SphereCellIdx n → Measure Sphere3 :=
    fun i => (sampleProb l k i.2).map (chartSphere i.1)
  let ν : SphereCellIdx n → Measure Sphere3 :=
    fun i => (SphereCells.uniformCell n i.2).map (chartSphere i.1)
  let : ∀ i, IsFiniteMeasure (μ i) := fun i =>
    Measure.isFiniteMeasure_map _ (chartSphere i.1)
  let : ∀ i, IsFiniteMeasure (ν i) := fun i =>
    Measure.isFiniteMeasure_map _ (chartSphere i.1)
  let E : SphereCellIdx n → SphereCellIdx n → ℝ :=
    fun i j => (w:ℝ)^2*mixedEnergy a (μ i) (ν i) (μ j) (ν j)
  have hp (i j : SphereCellIdx n) :
      (dist (SphereCells.center n i) (SphereCells.center n j) ≤ 16*L*mesh n →
        |E i j| ≤ C*(mesh n)^(4+a)) ∧
      (16*L*mesh n < dist (SphereCells.center n i) (SphereCells.center n j) →
        |E i j| ≤ C*(mesh n)^8*(dist (SphereCells.center n i) (SphereCells.center n j))^(a-4)) := by
    exact hpair n hn i.1 j.1 i.2 j.2 (sampleProb l k i.2) (SphereCells.uniformCell n i.2)
      (sampleProb l k j.2) (SphereCells.uniformCell n j.2)
      (GridDigital.sampleProb_reflection l k i.2) (SphereCells.uniformCell_reflection n i.2)
      (GridDigital.sampleProb_reflection l k j.2) (SphereCells.uniformCell_reflection n j.2)
      (sampleProb_closed_support l k i.2) (SphereCells.uniformCell_support n i.2)
      (sampleProb_closed_support l k j.2) (SphereCells.uniformCell_support n j.2)
  have hblock := SphereCells.actual_block_bound n hn E hL0 hR hC ha ha2 hLip
    (fun i j => (hp i j).1) (fun i j => (hp i j).2)
  have hb : defect a (∑ i : SphereCellIdx n, w • μ i) (∑ i : SphereCellIdx n, w • ν i)
      ≤ Q*(mesh n)^(2+a) := by
    exact (defect_le_weighted_abs_cells a ha.le w μ ν).trans hblock
  have hμ : (((6*4^(k+1):ℕ):ℝ≥0)⁻¹ • intervalCounting point (6*(l*4^(k+1))) (6*4^(k+1))) =
      ∑ i : SphereCellIdx n, w • μ i := empirical_mixture l k
  have hν : (∑ i : SphereCellIdx n, w • ν i)=sigma := SphereCells.uniform_mixture n hn
  rw [← hμ,hν] at hb
  have hmesh : mesh n = 2/(2:ℝ)^(k+1) := by
    unfold n mesh
    push_cast
    rw [pow_succ]
    field_simp
  rw [hmesh] at hb
  exact hb

/-- The single explicit sequence solves the all-prefix question for every
distance power in (0,2). All premises in this theorem are literal. -/
theorem optimal_prefixes (a : ℝ) (ha : 0<a) (ha2 : a<2) :
    ∃ B:ℝ, 0≤B ∧ ∀ n:ℕ,
      0 ≤ (n:ℝ)^2*I a-∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, dist (point i) (point j)^a ∧
      (n:ℝ)^2*I a-∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, dist (point i) (point j)^a ≤ B*(n:ℝ)^(1-a/2) := by
  obtain ⟨Q,hQ,hb⟩ := normalized_block_bound a ha ha2
  exact prefix_energy_of_normalized_blocks a ha ha2 (sphere_negative_type a ha ha2) point Q hQ hb

end SphereSequence

#print axioms SphereSequence.normalized_block_bound
#print axioms SphereSequence.optimal_prefixes
