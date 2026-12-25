module

public import problems.steinerberger_sphere_sequence.lean.GridDigital
public import problems.steinerberger_sphere_sequence.lean.ChartPointwise
public import problems.steinerberger_sphere_sequence.lean.EmpiricalMixture

@[expose] public section


noncomputable section
namespace SphereSequence.GridDigital
open GridCells
open scoped BigOperators

/-- The four actual points are exactly the four Boolean choices in the two
reflected coordinates. Valid for arbitrary additive monoid-valued functions. -/
theorem samples_sum_real_points {A:Type*} [AddCommMonoid A] (l m:ℕ) (i:CellIdx (2^m))
    (f:ℝ×ℝ→A) :
    (∑ k ∈ samples l m i, f (parameterReal (l*4^(m+1)+k))) =
      ∑ b : Bool×Bool, f (asReal (cellPoint (2^m) i.1.val i.2.val
        (delta (2^m) (raw l).1) (delta (2^m) (raw l).2) b)) := by
  calc
    _ = ∑ z ∈ cellSamples l m i.1.val i.2.val, f (asReal z) := by
      rw [← cellIndices_image,Finset.sum_image (fun _ _ _ _ h => blockMap_injective l m h)]
      rfl
    _ = _ := by
      have hinj := cellPoint_injective (2^m) i.1.val i.2.val (by positivity)
        (delta_interior m (raw_dyadic l).1).2.2 (delta_interior m (raw_dyadic l).2).2.2
      rw [cellSamples_eq l m _ _ i.1.isLt i.2.isLt,reflectedSamples,Finset.sum_image (fun _ _ _ _ h => hinj h)]

/-- Reflected Boolean point choices agree with the actual geometric reflection
in the parameter cell centre. This is not a spherical Euclidean reflection. -/
theorem real_cellPoint_reflection (l m:ℕ) (i:CellIdx (2^m)) (b:Bool×Bool) :
    reflectParam (GridCells.midpoint (2^m) i)
      (asReal (cellPoint (2^m) i.1.val i.2.val (delta (2^m) (raw l).1) (delta (2^m) (raw l).2) b)) =
    asReal (cellPoint (2^m) i.1.val i.2.val (delta (2^m) (raw l).1) (delta (2^m) (raw l).2) (!b.1,!b.2)) := by
  let N := 2^m
  let d := delta N (raw l).1
  let e := delta N (raw l).2
  obtain ⟨h1,h2⟩ := cellPoint_reflection N i.1.val i.2.val (by dsimp [N]; positivity) d e b
  have h1' := congrArg (fun x:ℚ=>(x:ℝ)) h1
  have h2' := congrArg (fun x:ℚ=>(x:ℝ)) h2
  push_cast at h1' h2'
  rw [mul_div_assoc] at h1' h2'
  apply Prod.ext
  · change ((i.1.val:ℝ)+1/2)/(N:ℝ)+(((i.1.val:ℝ)+1/2)/(N:ℝ)-
      ((cellPoint N i.1.val i.2.val d e b).1:ℝ)) = ((cellPoint N i.1.val i.2.val d e (!b.1,!b.2)).1:ℝ)
    linarith
  · change ((i.2.val:ℝ)+1/2)/(N:ℝ)+(((i.2.val:ℝ)+1/2)/(N:ℝ)-
      ((cellPoint N i.1.val i.2.val d e b).2:ℝ)) = ((cellPoint N i.1.val i.2.val d e (!b.1,!b.2)).2:ℝ)
    linarith

/-- The exact empirical distribution of each cell is invariant under the
reflection in parameter space. No equality of spherical centroids is assumed. -/
theorem samples_sum_reflect {A:Type*} [AddCommMonoid A] (l m:ℕ) (i:CellIdx (2^m)) (f:ℝ×ℝ→A) :
    (∑ k ∈ samples l m i, f (reflectParam (GridCells.midpoint (2^m) i) (parameterReal (l*4^(m+1)+k)))) =
      ∑ k ∈ samples l m i, f (parameterReal (l*4^(m+1)+k)) := by
  rw [samples_sum_real_points l m i (fun z=>f (reflectParam (GridCells.midpoint (2^m) i) z)),samples_sum_real_points l m i f]
  simp_rw [real_cellPoint_reflection]
  let σ : Bool ≃ Bool := ⟨Bool.not,Bool.not,(by intro x; cases x <;> rfl),(by intro x; cases x <;> rfl)⟩
  exact Fintype.sum_equiv (Equiv.prodCongr σ σ) _ _ (fun b=>rfl)

open MeasureTheory
open scoped NNReal ENNReal

theorem sampleProb_reflection (l m:ℕ) (i:CellIdx (2^m)) :
    (sampleProb l m i).map (reflectParam (GridCells.midpoint (2^m) i)) = sampleProb l m i := by
  unfold sampleProb
  have hm := reflectParam_measurable (GridCells.midpoint (2^m) i)
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_finset_sum hm.aemeasurable]
  simp_rw [Measure.map_dirac' hm]
  rw [samples_sum_reflect l m i Measure.dirac]

#print axioms sampleProb_reflection
#print axioms samples_sum_real_points
#print axioms samples_sum_reflect
end SphereSequence.GridDigital
