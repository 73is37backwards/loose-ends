module
public import problems.avkhadiev_hardy_problem8.lean.HardySphericalGraph
public import problems.avkhadiev_hardy_problem8.lean.HardyFacetPartition
public import problems.avkhadiev_hardy_problem8.lean.HardyRetainedPrisms

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Measure Set Metric
open scoped ENNReal BigOperators
namespace HardySphericalGraphArea
open HardySphericalGraph
open HardyFacetArea (intrinsicArea)
noncomputable section

local instance : Finite HardyRetainedPrisms.NormalIndices := HardyRetainedPrisms.normalIndices_finite
local instance : Fintype HardyRetainedPrisms.NormalIndices := Fintype.ofFinite _
local instance : Nonempty HardyRetainedPrisms.NormalIndices := ⟨HardyRetainedPrisms.normalIndexZero⟩

abbrev Index := Fin (Fintype.card HardyRetainedPrisms.NormalIndices)

local instance : Nonempty Index := Fin.pos_iff_nonempty.mp Fintype.card_pos

def normalIndex (i : Index) : HardyRetainedPrisms.NormalIndices :=
  (Fintype.equivFin HardyRetainedPrisms.NormalIndices).symm i

def outward (i : Index) : Space :=
  -WithLp.toLp 2 (HardyRetainedPrisms.inwardNormal (normalIndex i))

theorem outward_eq_grid (i : Index) :
    outward i=gridNormal (normalIndex i).val := by
  ext j
  fin_cases j <;> simp [outward,HardyRetainedPrisms.inwardNormal,gridNormal,
    HardyRetainedPrisms.gridSpacing,HardySphereNormals.normal]

theorem outward_mem (i : Index) : outward i∈normals := by
  rw [outward_eq_grid,normals]
  apply Finset.mem_image_of_mem
  let t := normalIndex i
  have ht := t.property
  obtain ⟨h0,h1⟩ := HardySphereNormals.grid_index_bound t.val.1 t.val.2 ht
  exact (mem_indexGrid t.val.1 t.val.2).mpr ⟨h0,h1,ht⟩

theorem outward_onto (n : Space) (hn : n∈normals) : ∃ i : Index, outward i=n := by
  rw [normals,Finset.mem_image] at hn
  obtain ⟨t,ht,rfl⟩ := hn
  let j : HardyRetainedPrisms.NormalIndices := ⟨t,((mem_indexGrid t.1 t.2).mp ht).2.2⟩
  let i := (Fintype.equivFin HardyRetainedPrisms.NormalIndices) j
  refine ⟨i,?_⟩
  rw [outward_eq_grid]
  have h : normalIndex i=j := by simp [normalIndex,i]
  rw [h]

def a (i : Index) : ℝ := outward i 0
def b (i : Index) : ℝ := outward i 1
def c (i : Index) : ℝ := outward i 2
def d (i : Index) : ℝ := 3/5-1/(-c i)

theorem c_down (i : Index) : c i≤ -(3/5) :=
  (normals_unit_down (outward i) (outward_mem i)).2

theorem c_neg (i : Index) : c i<0 := by linarith [c_down i]

theorem abc_unit (i : Index) : (a i)^2+(b i)^2+(c i)^2=1 := by
  have h : ‖outward i‖^2=1 := by rw [(normals_unit_down _ (outward_mem i)).1]; norm_num
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  exact h

theorem plane_crosswalk (x : Plane) (i : Index) :
    HardyFacetPartition.plane a b c d i x=planeHeight x (outward i) := by
  unfold HardyFacetPartition.plane HardyFacetPartition.slope planeHeight a b d c
  ring

theorem max_crosswalk (x : Plane) :
    HardyFacetPartition.maxHeight a b c d x=maxHeight normals normals_nonempty x := by
  apply le_antisymm
  · unfold HardyFacetPartition.maxHeight
    apply Finset.sup'_le
    intro i _
    rw [plane_crosswalk]
    exact planeHeight_le_max normals normals_nonempty x (outward i) (outward_mem i)
  · obtain ⟨n,hn,heq⟩ := maxHeight_attained normals normals_nonempty x
    obtain ⟨i,hi⟩ := outward_onto n hn
    rw [← heq,← hi,← plane_crosswalk]
    exact Finset.le_sup' (fun j => HardyFacetPartition.plane a b c d j x) (Finset.mem_univ _)

theorem interior_not_flat (x : Plane) (hx : ‖x‖<4/5) :
    x∉HardyFacetPartition.flatCell a b c d := by
  intro hf
  obtain ⟨i,hi⟩ := hf
  rw [plane_crosswalk] at hi
  have hb := sphere_graph_lower normals normals_unit_down x hx.le (outward i) (outward_mem i)
  have hq : (3/5:ℝ)<q0 x := by
    have hq0sq : q0 x ^ 2=1-‖x‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg x])
    apply (sq_lt_sq₀ (by norm_num : 0≤(3/5:ℝ)) (Real.sqrt_nonneg _)).mp
    change (3/5:ℝ)^2<(q0 x)^2
    have hρ := pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num : 2≠0)
    nlinarith only [hq0sq,hρ]
  linarith

theorem active_crosswalk (x : Plane) (hx : ‖x‖≤4/5) (i : Index)
    (hi : x∈HardyFacetPartition.activeCell a b c d i) :
    1/q0 x-12*(2:ℝ)^(-22:ℤ)≤HardyFacetPartition.factor a b c d x ∧
    -c i≤q0 x+4*(2:ℝ)^(-22:ℤ) ∧
    ‖vec x (HardyFacetPartition.maxHeight a b c d x-3/5)-outward i‖≤2*(2:ℝ)^(-22:ℤ) := by
  have hm : HardyFacetPartition.plane a b c d i x=HardyFacetPartition.maxHeight a b c d x := by
    unfold HardyFacetPartition.maxHeight
    apply le_antisymm (Finset.le_sup' _ (Finset.mem_univ i))
    exact Finset.sup'_le _ _ (fun j _ => hi.2.1 j)
  rw [plane_crosswalk,max_crosswalk] at hm
  obtain ⟨_,ht,hq,hf⟩ := dyadic_active_graph_cap x hx (outward i) (outward_mem i) hm
  rw [HardyFacetPartition.factor_active a b c d hi]
  refine ⟨by simpa only [one_div,c] using hf,hq,?_⟩
  rw [max_crosswalk]
  simpa only [neg_sub] using ht

theorem interior_factor (x : Plane) (hx : ‖x‖<4/5) :
    1/q0 x-12*(2:ℝ)^(-22:ℤ)≤HardyFacetPartition.factor a b c d x := by
  obtain hf | ⟨i,hi⟩ := HardyFacetPartition.partition_covers a b c d x
  · exact (interior_not_flat x hx hf).elim
  · exact (active_crosswalk x hx.le i hi).1

def patchFactor (x : Plane) : ℝ :=
  if ‖x‖=4/5 then 5/3 else HardyFacetPartition.factor a b c d x

theorem patchFactor_ae (K : Set Plane) :
    patchFactor =ᵐ[volume.restrict K] HardyFacetPartition.factor a b c d := by
  have hz : volume (sphere (0:Plane) (4/5))=0 := addHaar_sphere _ _ _
  have hev : ∀ᵐ x ∂(volume : Measure Plane), x∉sphere (0:Plane) (4/5) := by
    apply ae_iff.mpr
    have heq : {x : Plane | ¬ x∉sphere (0:Plane) (4/5)}=sphere (0:Plane) (4/5) := by
      ext x; simp only [mem_ofPred_eq,not_not]
    rw [heq]
    exact hz
  apply ae_restrict_of_ae
  filter_upwards [hev] with x hx
  have hn : ‖x‖≠4/5 := by simpa [Metric.mem_sphere,dist_zero_right] using hx
  simp [patchFactor,hn]

theorem patchFactor_nonneg (x : Plane) : 0≤patchFactor x := by
  unfold patchFactor
  split_ifs
  · norm_num
  · exact HardyFacetPartition.factor_nonneg a b c d c_neg x

theorem patchFactor_lower (x : Plane) (hx : ‖x‖≤4/5) :
    1/Real.sqrt (1-‖x‖^2)-12*(2:ℝ)^(-22:ℤ)≤patchFactor x := by
  by_cases h : ‖x‖=4/5
  · simp [patchFactor,h]
    norm_num
  · simpa only [patchFactor,ite_eq_right h,q0] using interior_factor x (lt_of_le_of_ne hx h)

theorem annulus_finite (u v : ℝ) :
    volume (HardyDiskArea.annulus u v)≠∞ := by
  apply measure_ne_top_of_subset (show HardyDiskArea.annulus u v⊆closedBall (0:Plane) (HardyDiskArea.radius u) from sdiff_subset)
  rw [EuclideanSpace.volume_closedBall_fin_two]
  finiteness

theorem patchFactor_integrable (K : Set Plane) (hK : volume K≠∞) :
    IntegrableOn patchFactor K :=
  (HardyFacetPartition.factor_integrable a b c d K hK).congr (patchFactor_ae K).symm

theorem cap_norm_bound (v : ℝ) {x : Plane} (hx : x∈HardyDiskArea.annulus (3/5) v) :
    ‖x‖≤4/5 := by
  have h : ‖x‖≤HardyDiskArea.radius (3/5) := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
  have hrad : HardyDiskArea.radius (3/5)=4/5 := by
    unfold HardyDiskArea.radius
    norm_num
  rwa [hrad] at h

/-- An unconditional cap area bound for the actual literal retained normals. -/
theorem actual_cap_area :
    (4/5)*Real.pi-(2:ℝ)^(-15:ℤ)≤
      (intrinsicArea Space).real (HardyFacetPartition.graph a b c d '' (HardyDiskArea.annulus (3/5) 1 \ HardyFacetPartition.flatCell a b c d)) := by
  let K := HardyDiskArea.annulus (3/5) 1
  have h := HardyDiskArea.cap_area_lower patchFactor (patchFactor_integrable K (annulus_finite _ _))
    (fun x _ => patchFactor_nonneg x) (fun x hx => patchFactor_lower x (cap_norm_bound _ hx))
  rw [integral_congr_ae (patchFactor_ae K)] at h
  rw [HardyFacetPartition.sloping_area_integral a b c d abc_unit c_neg K
    (HardyDiskArea.annulus_measurable _ _) (annulus_finite _ _)]
  exact h

/-- The good annulus has the asserted actual intrinsic area and good normal. -/
theorem actual_good_area :
    (3/10)*Real.pi-(2:ℝ)^(-15:ℤ)≤
      (intrinsicArea Space).real (HardyFacetPartition.graph a b c d '' (HardyDiskArea.annulus (3/5) (3/4) \ HardyFacetPartition.flatCell a b c d)) := by
  let K := HardyDiskArea.annulus (3/5) (3/4)
  have h := HardyDiskArea.good_area_lower patchFactor (patchFactor_integrable K (annulus_finite _ _))
    (fun x _ => patchFactor_nonneg x) (fun x hx => patchFactor_lower x (cap_norm_bound _ hx))
  rw [integral_congr_ae (patchFactor_ae K)] at h
  rw [HardyFacetPartition.sloping_area_integral a b c d abc_unit c_neg K
    (HardyDiskArea.annulus_measurable _ _) (annulus_finite _ _)]
  exact h

theorem actual_good_normal (x : Plane) (hx : x∈HardyDiskArea.annulus (3/5) (3/4))
    (i : Index) (hi : x∈HardyFacetPartition.activeCell a b c d i) :
    -c i≤4/5 := by
  have h := active_crosswalk x (cap_norm_bound _ hx) i hi
  have hq := (HardyDiskArea.annulus_bracket (by norm_num : 0≤(3/5:ℝ)) (by norm_num : (3/5:ℝ)≤3/4)
    (by norm_num : (3/4:ℝ)≤1) hx).2
  change q0 x≤3/4 at hq
  have hq' := h.2.1
  norm_num at hq'
  linarith

#print axioms outward_mem
#print axioms outward_onto
#print axioms max_crosswalk
#print axioms active_crosswalk
#print axioms patchFactor_ae
#print axioms actual_cap_area
#print axioms actual_good_area
#print axioms actual_good_normal
end
end HardySphericalGraphArea

end AvkhadievHardyProblem8
