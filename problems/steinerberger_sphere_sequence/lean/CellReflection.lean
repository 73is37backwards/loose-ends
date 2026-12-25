module

public import problems.steinerberger_sphere_sequence.lean.SphereCells
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence.SphereCells
open Set MeasureTheory Metric
open scoped ENNReal NNReal
open GridCells

lemma reflect_cell_iff (n : ℕ) (i : CellIdx n) (p : P) :
    reflectParam (midpoint n i) p ∈ cell n i ↔ p ∈ cell n i := by
  change (lo i.1 < middle i.1+(middle i.1-p.1) ∧ middle i.1+(middle i.1-p.1)<hi i.1) ∧
    (lo i.2 < middle i.2+(middle i.2-p.2) ∧ middle i.2+(middle i.2-p.2)<hi i.2) ↔
    (lo i.1<p.1 ∧ p.1<hi i.1) ∧ (lo i.2<p.2 ∧ p.2<hi i.2)
  rw [middle_eq i.1,middle_eq i.2]
  constructor <;> intro H <;> exact
    ⟨⟨by linarith [H.1.1,H.1.2],by linarith [H.1.1,H.1.2]⟩,
      ⟨by linarith [H.2.1,H.2.2],by linarith [H.2.1,H.2.2]⟩⟩

lemma reflect_closedCell_iff (n : ℕ) (i : CellIdx n) (p : P) :
    reflectParam (midpoint n i) p ∈ closedCell n i ↔ p ∈ closedCell n i := by
  change (lo i.1 ≤ middle i.1+(middle i.1-p.1) ∧ middle i.1+(middle i.1-p.1)≤hi i.1) ∧
    (lo i.2 ≤ middle i.2+(middle i.2-p.2) ∧ middle i.2+(middle i.2-p.2)≤hi i.2) ↔
    (lo i.1≤p.1 ∧ p.1≤hi i.1) ∧ (lo i.2≤p.2 ∧ p.2≤hi i.2)
  rw [middle_eq i.1,middle_eq i.2]
  constructor <;> intro H <;> exact
    ⟨⟨by linarith [H.1.1,H.1.2],by linarith [H.1.1,H.1.2]⟩,
      ⟨by linarith [H.2.1,H.2.2],by linarith [H.2.1,H.2.2]⟩⟩

lemma reflect_volume (c:P) : MeasurePreserving (reflectParam c) volume volume := by
  have H := (measurePreserving_add_left (volume:Measure P) (c+c)).comp
    (Measure.measurePreserving_neg (volume:Measure P))
  convert H using 1
  funext p
  unfold reflectParam
  change c+(c-p)=c+c+-p
  abel

theorem uniformCell_reflection (n : ℕ) (i : CellIdx n) :
    (uniformCell n i).map (reflectParam (midpoint n i)) = uniformCell n i := by
  have H := (reflect_volume (midpoint n i)).restrict_preimage (cell_measurable n i)
  have he : reflectParam (midpoint n i) ⁻¹' cell n i = cell n i := Set.ext (reflect_cell_iff n i)
  rw [he] at H
  exact (H.smul_measure ((volume : Measure P) (cell n i))⁻¹).map_eq

theorem uniformCell_support (n : ℕ) (i : CellIdx n) :
    ∀ᵐ p ∂uniformCell n i, p ∈ closedCell n i := by
  have H := (ae_restrict_mem (μ:=(volume:Measure P)) (cell_measurable n i)).mono
    (fun p hp ↦ cell_subset_closed n i hp)
  exact Measure.ae_smul_measure H ((volume:Measure P) (cell n i))⁻¹

theorem uniformCell_open_support (n : ℕ) (i : CellIdx n) :
    ∀ᵐ p ∂uniformCell n i, p ∈ cell n i :=
  Measure.ae_smul_measure (ae_restrict_mem (μ:=(volume:Measure P)) (cell_measurable n i))
    ((volume:Measure P) (cell n i))⁻¹

theorem uniformCell_closed (n : ℕ) (i : CellIdx n) :
    uniformCell n i = (volume (closedCell n i))⁻¹ • (volume:Measure P).restrict (closedCell n i) := by
  have he : cell n i =ᵐ[(volume:Measure P)] closedCell n i :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.mpr (cell_subset_closed n i),measure_empty],
      cell_boundary_null n i⟩
  rw [uniformCell,Measure.restrict_congr_set he,cell_volume,closedCell_volume]

#print axioms reflect_cell_iff
#print axioms reflect_volume
#print axioms uniformCell_reflection
#print axioms uniformCell_support
#print axioms uniformCell_closed
end SphereSequence.SphereCells
