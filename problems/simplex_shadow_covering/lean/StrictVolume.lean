module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic
@[expose] public section
namespace SimplexShadow
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

/-- Proper containment inside a full-dimensional compact convex set loses volume. -/
theorem volume_lt_of_proper_subset {n : ℕ} {K L : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) (hconv : Convex ℝ L)
    (hint : (interior L).Nonempty) (hsub : K ⊆ L) (hne : K ≠ L) :
    volume K < volume L := by
  have hnot : ¬ interior L ⊆ K := by
    intro h
    have H := closure_mono h
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint,
        hL.isClosed.closure_eq, hK.isClosed.closure_eq] at H
    exact hne (Subset.antisymm hsub H)
  obtain ⟨x, hx, hxK⟩ : ∃ x, x ∈ interior L ∧ x ∉ K := by simpa [Set.subset_def] using hnot
  have hopen : IsOpen (interior L \ K) := isOpen_interior.sdiff hK.isClosed
  have hpos : 0 < volume (interior L \ K) := by
    apply measure_pos_of_nonempty_interior
    rw [hopen.interior_eq]
    exact ⟨x, hx, hxK⟩
  have hdiff : 0 < volume (L \ K) := lt_of_lt_of_le hpos (measure_mono (sdiff_subset_sdiff_left interior_subset))
  have hs := measure_sdiff_add_inter (μ := volume) L hK.isClosed.measurableSet
  rw [inter_eq_right.mpr hsub] at hs
  rw [← hs]
  have hn : volume K ≠ ⊤ := hK.measure_ne_top
  have H := ENNReal.add_lt_add_right hn hdiff
  simpa using H

end SimplexShadow
