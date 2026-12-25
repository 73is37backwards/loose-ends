module

public import problems.steinerberger_sphere_sequence.lean.GridCells
public import problems.steinerberger_sphere_sequence.lean.ChartBridge
public import problems.steinerberger_sphere_sequence.lean.SpherePowerEnergy
public import problems.steinerberger_sphere_sequence.lean.BlockCount
public import problems.steinerberger_sphere_sequence.lean.ChartPointwise
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence.SphereCells
open Set MeasureTheory Metric
open scoped ENNReal NNReal BigOperators
open GridCells

abbrev sphereChart := SphereSequence.chartSphere

@[simp] theorem sphereChart_coe (j : Fin 6) (p : P) :
    (sphereChart j p : E)=CubeCharts.chart j p := rfl

theorem sphereChart_measurable (j : Fin 6) : Measurable (sphereChart j) :=
  SphereSequence.chartSphere_measurable j

def imageCell (n : ℕ) (i : SphereCellIdx n) : Set Sphere3 :=
  sphereChart i.1 '' cell n i.2

def center (n : ℕ) (i : SphereCellIdx n) : Sphere3 :=
  sphereChart i.1 (midpoint n i.2)

lemma openSquare_subset_square : CubeCharts.openSquare ⊆ CubeCharts.square :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma imageCell_preimage (n : ℕ) (i : SphereCellIdx n) :
    imageCell n i = Subtype.val ⁻¹' (CubeCharts.chart i.1 '' cell n i.2) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,rfl⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,Subtype.ext he⟩

theorem imageCells_disjoint (n : ℕ) :
    Pairwise (fun i j : SphereCellIdx n ↦ Disjoint (imageCell n i) (imageCell n j)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨q,hq,he'⟩ := hy
  have H : CubeCharts.chart i.1 p = CubeCharts.chart j.1 q :=
    congrArg Subtype.val (he.trans he'.symm)
  by_cases hh : i.1=j.1
  · have hn : i.2≠j.2 := fun h ↦ hne (Prod.ext hh h)
    rw [hh] at H
    have Hpq := CubeCharts.chart_inj j.1
      (closedCell_subset_square n i.2 (cell_subset_closed n i.2 hp))
      (closedCell_subset_square n j.2 (cell_subset_closed n j.2 hq)) H
    rw [← Hpq] at hq
    exact (Set.disjoint_left.mp (cells_disjoint n hn)) hp hq
  · exact (Set.disjoint_left.mp (CubeCharts.chart_open_disjoint hh))
      ⟨p,cell_subset_openSquare n i.2 hp,rfl⟩
      ⟨q,cell_subset_openSquare n j.2 hq,H.symm⟩

theorem imageCell_contain (n : ℕ) (i : SphereCellIdx n) {K:ℝ} (hK:0≤K)
    (hLip : ∀ (j:Fin 6) p q, p∈CubeCharts.square → q∈CubeCharts.square →
      ‖CubeCharts.chart j p-CubeCharts.chart j q‖≤K*‖p-q‖) :
    imageCell n i ⊆ closedBall (center n i) (K*mesh n) := by
  rintro x ⟨p,hp,rfl⟩
  have hp' := cell_subset_closed n i.2 hp
  have hc := cell_subset_closed n i.2 (midpoint_mem_cell n i.2)
  change ‖CubeCharts.chart i.1 p-CubeCharts.chart i.1 (midpoint n i.2)‖ ≤ _
  have H := hLip i.1 p (midpoint n i.2) (closedCell_subset_square n _ hp') (closedCell_subset_square n _ hc)
  apply H.trans
  have hnorm := closedCell_midpoint_dist n i.2 hp'
  have hm := mesh_pos (Fin.pos i.2.1)
  apply mul_le_mul_of_nonneg_left _ hK
  linarith

theorem sigma_cap (i : Sphere3) (r : ℝ) (hr : 0≤r) :
    sigma.real (closedBall i r) ≤ r^2/4 := by
  have hd : Module.finrank ℝ E3=3 := by simp
  rw [sigma,← BlockCount.sphereProb_eq_normalized E3 hd]
  exact BlockCount.sphere_cap_upper E3 hd i hr

#print axioms sphereChart_measurable
#print axioms imageCells_disjoint
#print axioms imageCell_contain
#print axioms sigma_cap
end SphereSequence.SphereCells
