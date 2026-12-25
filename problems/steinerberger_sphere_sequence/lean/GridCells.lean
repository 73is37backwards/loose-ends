module

public import problems.steinerberger_sphere_sequence.lean.CubeCharts
public import problems.steinerberger_sphere_sequence.lean.BlockCount
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence.GridCells
open Set MeasureTheory Metric
open scoped ENNReal BigOperators
abbrev P := ℝ × ℝ
abbrev E := CubeCharts.E
abbrev CellIdx (n : ℕ) := Fin n × Fin n
abbrev SphereCellIdx (n : ℕ) := Fin 6 × CellIdx n

def mesh (n : ℕ) : ℝ := 1/(n:ℝ)
def lo {n : ℕ} (i : Fin n) : ℝ := (i:ℕ)/(n:ℝ)
def hi {n : ℕ} (i : Fin n) : ℝ := ((i:ℕ)+1)/(n:ℝ)
def middle {n : ℕ} (i : Fin n) : ℝ := ((i:ℕ)+1/2)/(n:ℝ)

def cell (n : ℕ) (i : CellIdx n) : Set P :=
  Ioo (lo i.1) (hi i.1) ×ˢ Ioo (lo i.2) (hi i.2)

def closedCell (n : ℕ) (i : CellIdx n) : Set P :=
  Icc (lo i.1) (hi i.1) ×ˢ Icc (lo i.2) (hi i.2)

def midpoint (n : ℕ) (i : CellIdx n) : P := (middle i.1,middle i.2)

lemma mesh_pos {n : ℕ} (hn : 0 < n) : 0 < mesh n := by unfold mesh; positivity

lemma lo_nonneg {n : ℕ} (i : Fin n) : 0 ≤ lo i := by unfold lo; positivity

lemma hi_le_one {n : ℕ} (i : Fin n) : hi i ≤ 1 := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Fin.pos i)
  unfold hi
  apply (div_le_iff₀ hn).mpr
  rw [one_mul]
  exact_mod_cast (Nat.succ_le_of_lt i.isLt)

lemma lo_hi {n : ℕ} (i : Fin n) : lo i < hi i := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Fin.pos i)
  unfold lo hi
  exact (div_lt_div_iff_of_pos_right hn).mpr (by linarith)

lemma lo_middle {n : ℕ} (i : Fin n) : lo i < middle i := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Fin.pos i)
  unfold lo middle
  exact (div_lt_div_iff_of_pos_right hn).mpr (by linarith)

lemma middle_hi {n : ℕ} (i : Fin n) : middle i < hi i := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Fin.pos i)
  unfold middle hi
  exact (div_lt_div_iff_of_pos_right hn).mpr (by linarith)

lemma hi_sub_lo {n : ℕ} (i : Fin n) : hi i-lo i=mesh n := by
  unfold hi lo mesh
  ring

lemma middle_eq {n : ℕ} (i : Fin n) : middle i=(lo i+hi i)/2 := by
  unfold middle lo hi
  ring

lemma cell_subset_closed (n : ℕ) (i : CellIdx n) : cell n i ⊆ closedCell n i :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma cell_subset_openSquare (n : ℕ) (i : CellIdx n) : cell n i ⊆ CubeCharts.openSquare := by
  intro p hp
  exact ⟨⟨(lo_nonneg i.1).trans_lt hp.1.1,hp.1.2.trans_le (hi_le_one i.1)⟩,
    ⟨(lo_nonneg i.2).trans_lt hp.2.1,hp.2.2.trans_le (hi_le_one i.2)⟩⟩

lemma closedCell_subset_square (n : ℕ) (i : CellIdx n) : closedCell n i ⊆ CubeCharts.square := by
  intro p hp
  exact ⟨⟨(lo_nonneg i.1).trans hp.1.1,hp.1.2.trans (hi_le_one i.1)⟩,
    ⟨(lo_nonneg i.2).trans hp.2.1,hp.2.2.trans (hi_le_one i.2)⟩⟩

lemma midpoint_mem_cell (n : ℕ) (i : CellIdx n) : midpoint n i ∈ cell n i :=
  ⟨⟨lo_middle i.1,middle_hi i.1⟩,⟨lo_middle i.2,middle_hi i.2⟩⟩

lemma cell_measurable (n : ℕ) (i : CellIdx n) : MeasurableSet (cell n i) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma closedCell_measurable (n : ℕ) (i : CellIdx n) : MeasurableSet (closedCell n i) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma interval_disjoint {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j) (hi j)) := by
  wlog hij : i < j
  · have H : j < i := lt_of_le_of_ne (le_of_not_gt hij) hne.symm
    exact (this hne.symm H).symm
  have hn : (0:ℝ)<n := by exact_mod_cast (Fin.pos i)
  have H : hi i ≤ lo j := by
    unfold lo hi
    apply (div_le_div_iff_of_pos_right hn).mpr
    exact_mod_cast (Nat.succ_le_of_lt hij)
  exact Set.disjoint_left.mpr (fun x hx hy ↦ (not_lt_of_ge H) (hy.1.trans hx.2))

theorem cells_disjoint (n : ℕ) : Pairwise (fun i j : CellIdx n ↦ Disjoint (cell n i) (cell n j)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  by_cases H : i.1 = j.1
  · have H' : i.2 ≠ j.2 := fun h ↦ hne (Prod.ext H h)
    exact (Set.disjoint_left.mp (interval_disjoint H')) hp.2 hq.2
  · exact (Set.disjoint_left.mp (interval_disjoint H)) hp.1 hq.1

theorem cell_volume (n : ℕ) (i : CellIdx n) :
    volume (cell n i) = ENNReal.ofReal ((mesh n)^2) := by
  have hn : 0<n := Fin.pos i.1
  change ((volume : Measure ℝ).prod volume) (Ioo (lo i.1) (hi i.1) ×ˢ Ioo (lo i.2) (hi i.2)) = _
  rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,hi_sub_lo,hi_sub_lo,
    ← ENNReal.ofReal_mul (mesh_pos hn).le,pow_two]

theorem closedCell_volume (n : ℕ) (i : CellIdx n) :
    volume (closedCell n i) = ENNReal.ofReal ((mesh n)^2) := by
  have hn : 0<n := Fin.pos i.1
  change ((volume : Measure ℝ).prod volume) (Icc (lo i.1) (hi i.1) ×ˢ Icc (lo i.2) (hi i.2)) = _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,hi_sub_lo,hi_sub_lo,
    ← ENNReal.ofReal_mul (mesh_pos hn).le,pow_two]

theorem cell_boundary_null (n : ℕ) (i : CellIdx n) :
    volume (closedCell n i \ cell n i) = 0 := by
  rw [measure_sdiff (cell_subset_closed n i) (cell_measurable n i).nullMeasurableSet,
    cell_volume,closedCell_volume,tsub_self]
  rw [cell_volume]; exact ENNReal.ofReal_ne_top

lemma square_volume : volume CubeCharts.square = 1 := by
  change ((volume : Measure ℝ).prod volume) (Icc 0 1 ×ˢ Icc 0 1) = _
  rw [Measure.prod_prod,Real.volume_Icc]
  norm_num

theorem grid_partition_ae (n : ℕ) (hn : 0 < n) :
    (⋃ i : CellIdx n, cell n i) =ᵐ[(volume : Measure P)] CubeCharts.square := by
  have hu : (⋃ i : CellIdx n, cell n i) ⊆ CubeCharts.square := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact closedCell_subset_square n i (cell_subset_closed n i hi)
  have hm : volume (⋃ i : CellIdx n, cell n i) = 1 := by
    rw [measure_iUnion (cells_disjoint n) (cell_measurable n)]
    simp only [cell_volume,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    have H : (n:ℝ) * n * (mesh n)^2 = 1 := by unfold mesh; field_simp
    rw [H,ENNReal.ofReal_one]
  have hmeas : MeasurableSet (⋃ i : CellIdx n, cell n i) := MeasurableSet.iUnion (cell_measurable n)
  have hd : volume (CubeCharts.square \ ⋃ i : CellIdx n, cell n i)=0 := by
    rw [measure_sdiff hu hmeas.nullMeasurableSet (by rw [hm]; exact ENNReal.one_ne_top),square_volume,hm,tsub_self]
  exact (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.mpr hu,measure_empty],hd⟩)

theorem closedCell_midpoint_dist (n : ℕ) (i : CellIdx n) {p : P}
    (hp : p∈closedCell n i) : ‖p-midpoint n i‖ ≤ mesh n/2 := by
  rw [Prod.norm_def,max_le_iff]
  change |p.1-middle i.1| ≤ mesh n/2 ∧ |p.2-middle i.2| ≤ mesh n/2
  rw [middle_eq i.1,middle_eq i.2,abs_le,abs_le]
  have H1 := hi_sub_lo i.1
  have H2 := hi_sub_lo i.2
  exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩

/-- Uniform rectangular area and exact disjointness are enough for the
geometric cell count; no delicate explicit treatment of seams is required. -/
theorem sphereCell_card (n : ℕ) (hn : 0<n) :
    (Fintype.card (SphereCellIdx n):ℝ) = 6/(mesh n)^2 := by
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  unfold mesh
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

#print axioms cells_disjoint
#print axioms cell_volume
#print axioms cell_boundary_null
#print axioms grid_partition_ae
#print axioms closedCell_midpoint_dist
#print axioms sphereCell_card
end SphereSequence.GridCells
