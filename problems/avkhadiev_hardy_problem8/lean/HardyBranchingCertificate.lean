module
public import problems.avkhadiev_hardy_problem8.lean.HardySphericalGraphArea
public import problems.avkhadiev_hardy_problem8.lean.HardyFixedGrid
public import problems.avkhadiev_hardy_problem8.lean.HardyStripArea
public import problems.avkhadiev_hardy_problem8.lean.HardySphereCertificate
public import problems.avkhadiev_hardy_problem8.lean.HardyTemplateStrips

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Measure Set Metric
open scoped ENNReal BigOperators
namespace HardyBranchingCertificate
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000
open HardyIFSAttractor HardyRetainedPrisms HardyPeriodicAttractor
open HardyFacetArea (intrinsicArea intrinsicArea_image intrinsicArea_plane)
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev I := NormalIndices
abbrev KIndex := Fin 2 → ℤ

local instance : Finite I := normalIndices_finite
local instance : Fintype I := Fintype.ofFinite _
local instance : Nonempty I := ⟨normalIndexZero⟩
local instance : Nonempty HardySphericalGraphArea.Index := Fin.pos_iff_nonempty.mp Fintype.card_pos

def lift (x : Plane) : V := ![x 0,x 1,0]
def flatten (Y : V) : Plane := WithLp.toLp 2 ![Y 0,Y 1]

/-- The actual literal chart uses exactly the same raw frame and origin as
latticeSite, not an independently chosen orientation. -/
def rawChart (l : Option I) (x : Plane) : V :=
  facetOrigin inwardNormal l + frame (normalFor inwardNormal l+e3) (lift x)

def chart (l : Option I) (x : Plane) : Space := WithLp.toLp 2 (rawChart l x)

theorem lift_dist (x y : Plane) : euclideanDist (lift x) (lift y)=dist x y := by
  have he := euclidean_sq (lift x) (lift y)
  rw [Fin.sum_univ_three] at he
  change euclideanDist (lift x) (lift y)^2=(x 0-y 0)^2+(x 1-y 1)^2+(0-0)^2 at he
  have hh : dist x y ^2=(x 0-y 0)^2+(x 1-y 1)^2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rfl
  nlinarith [euclidean_nonneg (lift x) (lift y),dist_nonneg (x := x) (y := y)]

theorem normalFor_unit (l : Option I) : dot3 (normalFor inwardNormal l) (normalFor inwardNormal l)=1 := by
  cases l with
  | none => norm_num [normalFor,dot3,e3]
  | some i => exact inwardNormal_unit i

theorem chart_isometry (l : Option I) : Isometry (chart l) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  unfold chart
  rw [← euclideanDist_eq_PiL2]
  have hv := inward_frame_nonzero (normalFor_pos inwardNormal inwardNormal_pos l)
  have he : euclideanDist (rawChart l x) (rawChart l y) =
      euclideanDist (frame (normalFor inwardNormal l+e3) (lift x))
        (frame (normalFor inwardNormal l+e3) (lift y)) := by
    rw [euclideanDist_eq_PiL2,euclideanDist_eq_PiL2]
    simp [rawChart,dist_eq_norm]
  rw [he,frame_preserves_euclideanDist hv,lift_dist]

theorem chart_lattice (l : Option I) (k : KIndex) :
    rawChart l (HardyFixedGrid.center mesh k)=latticeSite inwardNormal l k := by
  unfold rawChart latticeSite
  congr 1
  have he : lift (HardyFixedGrid.center mesh k)=mesh • tangentVector k := by
    funext j
    fin_cases j <;> simp [lift,HardyFixedGrid.center,tangentVector]
  rw [he]
  exact (frameLinear _).map_smul _ _

/-- All chart points are on the supporting plane, whether or not they are
inside the clipped facet. -/
theorem chart_plane (l : Option I) (x : Plane) :
    match l with
    | none => rawChart l x 2=0
    | some i => rawChart l x 2=eval (sphericalPlane (inwardNormal i)) (rawChart l x) := by
  cases l with
  | none =>
    have h := inward_component (m := e3) (by norm_num [dot3,e3]) (by norm_num [e3]) (lift x)
    change 0*frame (e3+e3) (lift x) 0 + 0*frame (e3+e3) (lift x) 1 +
      1*frame (e3+e3) (lift x) 2=0 at h
    change 0+frame (e3+e3) (lift x) 2=0
    linarith
  | some i =>
    let m := inwardNormal i
    have hu : dot3 m m=1 := inwardNormal_unit i
    have hm : 0<m 2 := inwardNormal_pos i
    have hh := inward_component hu hm (lift x)
    change dot3 m (frame (m+e3) (lift x))=0 at hh
    unfold dot3 at hh
    change (sphereCenter-m+frame (m+e3) (lift x)) 2=
      eval (sphericalPlane m) (sphereCenter-m+frame (m+e3) (lift x))
    unfold eval sphericalPlane
    simp only [Pi.add_apply,Pi.sub_apply]
    change (3/5-m 2+frame (m+e3) (lift x) 2)=
      -(m 0)/(m 2)*(0-m 0+frame (m+e3) (lift x) 0)+
      -(m 1)/(m 2)*(0-m 1+frame (m+e3) (lift x) 1)+(3/5-1/(m 2))
    unfold dot3 at hu
    field_simp [hm.ne']
    nlinarith

/-- Any point on the actual plane has a chart coordinate, by reflection
involutivity and the exact normal-component identity. -/
theorem chart_onto_plane (l : Option I) (Y : V)
    (hY : match l with | none => Y 2=0 | some i => Y 2=eval (sphericalPlane (inwardNormal i)) Y) :
    ∃ x : Plane, rawChart l x=Y := by
  let m := normalFor inwardNormal l
  let O := facetOrigin inwardNormal l
  let v := m+e3
  let W := frame v (Y-O)
  have hv := inward_frame_nonzero (normalFor_pos inwardNormal inwardNormal_pos l)
  have hdot : dot3 m (Y-O)=0 := by
    cases l with
    | none =>
      change Y 2=0 at hY
      change 0*(Y 0-0)+0*(Y 1-0)+1*(Y 2-0)=0
      linarith
    | some i =>
      have hu := inwardNormal_unit i
      have hm := inwardNormal_pos i
      change Y 2=eval (sphericalPlane (inwardNormal i)) Y at hY
      unfold eval sphericalPlane at hY
      field_simp [hm.ne'] at hY
      change dot3 (inwardNormal i) (Y-(sphereCenter-inwardNormal i))=0
      unfold dot3 at hu ⊢
      simp only [Pi.sub_apply]
      change inwardNormal i 0*(Y 0-(0-inwardNormal i 0))+
        inwardNormal i 1*(Y 1-(0-inwardNormal i 1))+
        inwardNormal i 2*(Y 2-(3/5-inwardNormal i 2))=0
      nlinarith
  have hW : W 2=0 := by
    have hh := inward_component (normalFor_unit l) (normalFor_pos inwardNormal inwardNormal_pos l) W
    change dot3 m (frame v (frame v (Y-O)))=W 2 at hh
    rw [frame_involutive hv,hdot] at hh
    exact hh.symm
  have he : lift (flatten W)=W := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact hW.symm
  refine ⟨flatten W,?_⟩
  change O+frame v (lift (flatten W))=Y
  rw [he,show W=frame v (Y-O) from rfl,frame_involutive hv]
  abel

theorem chart_onto_facet (l : Option I) (Y : V) (hY : OnFacet inwardNormal l Y) :
    ∃ x : Plane, rawChart l x=Y := by
  apply chart_onto_plane
  cases l <;> exact hY.1

def bigClearance : ℝ := 110*(2:ℝ)^12*(2:ℝ)^(-256:ℤ)

theorem rounding_radius : Real.sqrt 2*(mesh/2) ≤ 2*(2:ℝ)^(-256:ℤ) := by
  have hs : Real.sqrt 2≤(3/2:ℝ) := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hh := mul_le_mul_of_nonneg_right hs (show 0≤mesh/2 by unfold mesh; positivity)
  have hnum : (3/2:ℝ)*(mesh/2)≤2*(2:ℝ)^(-256:ℤ) := by norm_num [mesh]
  exact hh.trans hnum

theorem clear_margin_transfer {L : HardyRetainedPrisms.Plane} {Y Z : V}
    (hY : clear bigClearance L Y) (hd : euclideanDist Z Y≤2*(2:ℝ)^(-256:ℤ)) :
    clear clearance L Z := by
  have hdist : euclideanDist Z Y≤bigClearance-clearance := hd.trans (by norm_num [bigClearance,clearance])
  have hl := line_lipschitz L Z Y
  have hh := mul_le_mul_of_nonneg_left hdist (slopeNorm_nonneg L)
  have htri : |eval L Y|≤|eval L Z|+|eval L Z-eval L Y| := by
    calc
      _ = |eval L Z-(eval L Z-eval L Y)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  unfold clear at hY ⊢
  nlinarith

theorem arrangement_transfer {Y Z : V}
    (hY : ArrangementClear inwardNormal bigClearance Y) (hd : euclideanDist Z Y≤2*(2:ℝ)^(-256:ℤ)) :
    ArrangementClear inwardNormal clearance Z := by
  have hdist : euclideanDist Z Y≤bigClearance-clearance := hd.trans (by norm_num [bigClearance,clearance])
  have h0 := (euclidean_coord Z Y 0).trans hdist
  have h1 := (euclidean_coord Z Y 1).trans hdist
  exact ⟨fun i => clear_margin_transfer (hY.1 i) hd,
    fun i j => clear_margin_transfer (hY.2.1 i j) hd,
    ⟨by linarith [(abs_le.mp h0).1,hY.2.2.1.1],
      by linarith [(abs_le.mp h0).2,hY.2.2.1.2]⟩,
    ⟨by linarith [(abs_le.mp h1).1,hY.2.2.2.1],
      by linarith [(abs_le.mp h1).2,hY.2.2.2.2]⟩⟩

/-- A safe chart point has enough clearance and tangential room for rounding
to a literal retained lattice center. -/
def safe (l : Option I) (Y : V) : Prop :=
  OnFacet inwardNormal l Y ∧ ArrangementClear inwardNormal bigClearance Y ∧
  match l with
  | none => True
  | some _ => euclideanDist Y (facetOrigin inwardNormal l) ≤ 2*(2:ℝ)^(-22:ℤ)

theorem safe_chart_round (l : Option I) (x : Plane) (hx : safe l (rawChart l x)) :
    retained inwardNormal l (HardyFixedGrid.rounded mesh x) := by
  let k := HardyFixedGrid.rounded mesh x
  let Y := rawChart l x
  let Z := latticeSite inwardNormal l k
  have hmesh : 0<mesh := by unfold mesh; positivity
  have hd : euclideanDist Z Y≤2*(2:ℝ)^(-256:ℤ) := by
    change euclideanDist (latticeSite inwardNormal l k) (rawChart l x)≤_
    rw [← chart_lattice,euclideanDist_eq_PiL2]
    change dist (chart l (HardyFixedGrid.center mesh k)) (chart l x)≤_
    rw [(chart_isometry l).dist_eq,dist_comm]
    exact (HardyFixedGrid.cell_dist mesh hmesh k x (HardyFixedGrid.mem_round_cell mesh hmesh x)).trans rounding_radius
  have hd' : euclideanDist Z Y≤bigClearance := hd.trans (by norm_num [bigClearance])
  have hc := arrangement_transfer hx.2.1 hd
  refine ⟨?_,hc,?_⟩
  · have hplane := chart_plane l (HardyFixedGrid.center mesh k)
    rw [chart_lattice] at hplane
    cases l with
    | none =>
      obtain ⟨_,i,hi⟩ := hx.1
      exact ⟨hplane,i,clear_sign_nonneg (hx.2.1.1 i) hd' hi⟩
    | some i =>
      have hh := sloping_facet_stays_active inwardNormal hx.1 hx.2.1 hd'
      exact ⟨hplane,by rw [hplane]; exact hh.1,fun j => (hh.2 j).trans_eq hplane.symm⟩
  · cases l with
    | none => trivial
    | some i =>
      have hh := euclidean_triangle Z Y (facetOrigin inwardNormal (some i))
      exact hh.trans (by
        have hδ := hx.2.2
        change euclideanDist Y (facetOrigin inwardNormal (some i))≤2*(2:ℝ)^(-22:ℤ) at hδ
        have ht := add_le_add hd hδ
        exact ht.trans (by norm_num))

/-- Each facet's literal retained grid is finite, without enumerating it. -/
theorem facet_retained_finite (l : Option I) :
    {k : KIndex | retained inwardNormal l k}.Finite := by
  have hf : Finite (RetainedSites inwardNormal) :=
    retained_sites_finite inwardNormal inwardNormal_unit inwardNormal_pos normalIndexZero inwardNormal_zero
  let : Finite {k : KIndex | retained inwardNormal l k} := Finite.of_injective
    (fun k : {k : KIndex | retained inwardNormal l k} => (⟨(l,k.val),k.property⟩ : RetainedSites inwardNormal))
    (fun k j h => Subtype.ext (congrArg (fun z : RetainedSites inwardNormal => z.val.2) h))
  exact Set.toFinite _

def facetSites (l : Option I) : Finset KIndex := (facet_retained_finite l).toFinset

/-- All safe points in a facet are covered by precisely the fixed retained
lattice's cells; each cell has area mesh². -/
theorem safe_area_count (l : Option I) (A : Set Space)
    (hA : ∀ X∈A, safe l (WithLp.ofLp X)) :
    intrinsicArea Space A ≤ ((facetSites l).card : ℝ≥0∞)*ENNReal.ofReal (mesh^2) := by
  let K := chart l ⁻¹' A
  have himage : chart l '' K=A := by
    ext X
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hX
      obtain ⟨x,hx⟩ := chart_onto_facet l (WithLp.ofLp X) (hA X hX).1
      have he : chart l x=X := by unfold chart; rw [hx]
      exact ⟨x,by change chart l x∈A; rwa [he],he⟩
  have hcover : K⊆⋃ k∈facetSites l, HardyFixedGrid.cell mesh k := by
    intro x hx
    let k := HardyFixedGrid.rounded mesh x
    have hret := safe_chart_round l x (hA (chart l x) hx)
    have hmem : k∈facetSites l := (Set.Finite.mem_toFinset _).mpr hret
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hmem,HardyFixedGrid.mem_round_cell mesh (by unfold mesh; positivity) x⟩⟩
  rw [← himage,intrinsicArea_image (chart_isometry l),intrinsicArea_plane]
  calc
    _ ≤ volume (⋃ k∈facetSites l,HardyFixedGrid.cell mesh k) := measure_mono hcover
    _ ≤ ∑ k∈facetSites l, volume (HardyFixedGrid.cell mesh k) := measure_biUnion_finset_le _ _
    _ = _ := by simp [HardyFixedGrid.cell_volume mesh (by unfold mesh; positivity)]

open HardySphericalGraphArea in
/-- Raw plane evaluations agree with the exact Euclidean supporting height,
independently of the height coordinate. -/
theorem literal_plane_crosswalk (i : Index) (x : HardySphericalGraph.Plane) (Y : V)
    (hx : Y 0=x 0) (hy : Y 1=x 1) :
    eval (sphericalPlane (inwardNormal (normalIndex i))) Y =
      HardyFacetPartition.plane a b c d i x := by
  rw [plane_crosswalk]
  unfold eval sphericalPlane HardySphericalGraph.planeHeight
  have he (j : Fin 3) : outward i j= -inwardNormal (normalIndex i) j := rfl
  rw [he 0,he 1,he 2,hx,hy]
  ring

open HardySphericalGraphArea in
theorem active_graph_safe (x : HardySphericalGraph.Plane) (hx : ‖x‖≤4/5)
    (i : Index) (hi : x∈HardyFacetPartition.activeCell a b c d i)
    (hclear : ArrangementClear inwardNormal bigClearance (WithLp.ofLp (HardyFacetPartition.graph a b c d x))) :
    safe (some (normalIndex i)) (WithLp.ofLp (HardyFacetPartition.graph a b c d x)) := by
  let Y := WithLp.ofLp (HardyFacetPartition.graph a b c d x)
  have hy0 : Y 0=x 0 := rfl
  have hy1 : Y 1=x 1 := rfl
  have hy2 : Y 2=HardyFacetPartition.plane a b c d i x := HardyFacetPartition.active_height a b c d hi
  have hmax : HardyFacetPartition.plane a b c d i x=HardyFacetPartition.maxHeight a b c d x := by
    unfold HardyFacetPartition.maxHeight
    apply le_antisymm (Finset.le_sup' _ (Finset.mem_univ i))
    exact Finset.sup'_le _ _ (fun j _ => hi.2.1 j)
  change safe (some (normalIndex i)) Y
  refine ⟨?_,hclear,?_⟩
  · refine ⟨by rw [literal_plane_crosswalk i x Y hy0 hy1]; exact hy2,by rw [hy2]; exact hi.1.le,?_⟩
    intro j
    let k := (Fintype.equivFin I) j
    have hj : normalIndex k=j := by simp [normalIndex,k]
    rw [← hj,literal_plane_crosswalk k x Y hy0 hy1,hy2]
    exact hi.2.1 k
  · have hh := (active_crosswalk x hx i hi).2.2
    rw [euclideanDist_eq_PiL2,dist_eq_norm]
    have he : WithLp.toLp 2 Y - WithLp.toLp 2 (facetOrigin inwardNormal (some (normalIndex i))) =
        HardySphericalGraph.vec x (HardyFacetPartition.maxHeight a b c d x-3/5)-outward i := by
      ext j
      fin_cases j
      · change Y 0-(0-inwardNormal (normalIndex i) 0)=x 0-(-inwardNormal (normalIndex i) 0)
        rw [hy0]; ring
      · change Y 1-(0-inwardNormal (normalIndex i) 1)=x 1-(-inwardNormal (normalIndex i) 1)
        rw [hy1]; ring
      · change Y 2-(3/5-inwardNormal (normalIndex i) 2)=
          HardyFacetPartition.maxHeight a b c d x-3/5-(-inwardNormal (normalIndex i) 2)
        rw [hy2,hmax]; ring
    rw [he]
    exact hh

open HardySphericalGraphArea in
/-- A projected active cell inside the cap, with arrangement clearance, gives
the corresponding exact intrinsic area bound by retained-site count. -/
theorem active_cell_count (K : Set HardySphericalGraph.Plane) (hK : MeasurableSet K)
    (hdisk : ∀ x∈K, ‖x‖≤4/5)
    (hclear : ∀ x∈K, ArrangementClear inwardNormal bigClearance (WithLp.ofLp (HardyFacetPartition.graph a b c d x)))
    (i : Index) :
    ENNReal.ofReal ((-c i)⁻¹)*volume (K∩HardyFacetPartition.activeCell a b c d i) ≤
      ((facetSites (some (normalIndex i))).card:ℝ≥0∞)*ENNReal.ofReal (mesh^2) := by
  let A := HardyFacetArea.graphPoint (a i) (b i) (c i) (d i) '' (K∩HardyFacetPartition.activeCell a b c d i)
  have hs : ∀ X∈A, safe (some (normalIndex i)) (WithLp.ofLp X) := by
    rintro X ⟨x,hx,rfl⟩
    rw [← HardyFacetPartition.graph_active_eq a b c d hx.2]
    exact active_graph_safe x (hdisk x hx.1) i hx.2 (hclear x hx.1)
  have hcount := safe_area_count (some (normalIndex i)) A hs
  rwa [HardyFacetArea.graph_area _ _ _ _ (abc_unit i) (c_neg i) _
    (hK.inter (HardyFacetPartition.active_measurable a b c d i))] at hcount

open HardySphericalGraphArea in
def slopeCount : ℕ := ∑ i : Index, (facetSites (some (normalIndex i))).card

open HardySphericalGraphArea in
def goodCount : ℕ := ∑ i : Index, if -c i≤4/5 then (facetSites (some (normalIndex i))).card else 0

def flatCount : ℕ := (facetSites none).card

open HardySphericalGraphArea in
theorem slopeCount_area (K : Set HardySphericalGraph.Plane) (hK : MeasurableSet K)
    (hdisk : ∀ x∈K, ‖x‖≤4/5)
    (hclear : ∀ x∈K, ArrangementClear inwardNormal bigClearance (WithLp.ofLp (HardyFacetPartition.graph a b c d x))) :
    intrinsicArea Space (HardyFacetPartition.graph a b c d '' (K \ HardyFacetPartition.flatCell a b c d)) ≤
      (slopeCount:ℝ≥0∞)*ENNReal.ofReal (mesh^2) := by
  rw [HardyFacetPartition.sloping_area_sum a b c d abc_unit c_neg K hK]
  calc
    _ ≤ ∑ i : Index, ((facetSites (some (normalIndex i))).card:ℝ≥0∞)*ENNReal.ofReal (mesh^2) :=
      Finset.sum_le_sum (fun i _ => active_cell_count K hK hdisk hclear i)
    _ = _ := by rw [← Finset.sum_mul]; simp [slopeCount]

open HardySphericalGraphArea in
theorem goodCount_area (K : Set HardySphericalGraph.Plane) (hK : MeasurableSet K)
    (hgood : K⊆HardyDiskArea.annulus (3/5) (3/4))
    (hclear : ∀ x∈K, ArrangementClear inwardNormal bigClearance (WithLp.ofLp (HardyFacetPartition.graph a b c d x))) :
    intrinsicArea Space (HardyFacetPartition.graph a b c d '' (K \ HardyFacetPartition.flatCell a b c d)) ≤
      (goodCount:ℝ≥0∞)*ENNReal.ofReal (mesh^2) := by
  rw [HardyFacetPartition.sloping_area_sum a b c d abc_unit c_neg K hK]
  calc
    _ ≤ ∑ i : Index, (if -c i≤4/5 then ((facetSites (some (normalIndex i))).card:ℝ≥0∞) else 0)*ENNReal.ofReal (mesh^2) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hg : -c i≤4/5
      · simp only [hg,ite_true]
        exact active_cell_count K hK (fun x hx => cap_norm_bound _ (hgood hx)) hclear i
      · have hempty : K∩HardyFacetPartition.activeCell a b c d i=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact hg (actual_good_normal x (hgood hx.1) i hx.2)
        simp [hg,hempty]
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      unfold goodCount
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl

/-- Flat-face area/count comparison using the actual horizontal chart. -/
theorem flatCount_area (K : Set Plane) (hK : MeasurableSet K)
    (hflat : ∀ x∈K, ∃ i : I, 0≤eval (sphericalPlane (inwardNormal i)) (lift x))
    (hclear : ∀ x∈K, ArrangementClear inwardNormal bigClearance (lift x)) :
    volume K≤(flatCount:ℝ≥0∞)*ENNReal.ofReal (mesh^2) := by
  let A := HardyFacetArea.graphPoint 0 0 (-1) 0 '' K
  have he (x : Plane) : WithLp.ofLp (HardyFacetArea.graphPoint 0 0 (-1) 0 x)=lift x := by
    funext j
    fin_cases j <;> simp [HardyFacetArea.graphPoint,lift]
  have hs : ∀ X∈A, safe none (WithLp.ofLp X) := by
    rintro X ⟨x,hx,rfl⟩
    rw [he]
    exact ⟨⟨rfl,hflat x hx⟩,hclear x hx,trivial⟩
  have hh := safe_area_count none A hs
  rw [HardyFacetArea.graph_area _ _ _ _ (by norm_num) (by norm_num) K hK] at hh
  simpa [flatCount] using hh

open HardySphericalGraphArea in
theorem factor_upper (x : HardySphericalGraph.Plane) :
    HardyFacetPartition.factor a b c d x≤5/3 := by
  obtain hf | ⟨i,hi⟩ := HardyFacetPartition.partition_covers a b c d x
  · have hz : HardyFacetPartition.factor a b c d x=0 := by
      classical
      unfold HardyFacetPartition.factor
      apply Finset.sum_eq_zero
      intro i _
      have hn : x∉HardyFacetPartition.activeCell a b c d i := fun hi =>
        Set.disjoint_left.mp (HardyFacetPartition.active_flat_disjoint a b c d i) hi hf
      simp [hn]
    rw [hz]; norm_num
  · rw [HardyFacetPartition.factor_active a b c d hi]
    have hc := c_down i
    rw [← one_div]
    apply (div_le_iff₀ (by linarith)).2
    linarith

open HardySphericalGraphArea in
theorem area_loss (K B : Set HardySphericalGraph.Plane) (hK : MeasurableSet K)
    (hB : MeasurableSet B) (hKfin : volume K≠∞) (hBfin : volume B≠∞) :
    (∫ x in K, HardyFacetPartition.factor a b c d x) - (5/3)*volume.real B ≤
      ∫ x in K \ B, HardyFacetPartition.factor a b c d x := by
  have hf := HardyFacetPartition.factor_integrable a b c d K hKfin
  have hsplit := integral_inter_add_sdiff hB hf
  have hfin : volume (K∩B)≠∞ := measure_ne_top_of_subset inter_subset_right hBfin
  have hle := setIntegral_mono_on (hf.mono_set inter_subset_left) (integrableOn_const (C := (5/3:ℝ)) hfin)
    (hK.inter hB) (fun x _ => factor_upper x)
  rw [setIntegral_const,smul_eq_mul] at hle
  have hvol := measureReal_mono (μ := volume) (show K∩B⊆B from inter_subset_right) hBfin
  linarith

open HardySphericalGraphArea in
theorem cap_count_lower (B : Set Plane) (hB : MeasurableSet B) (hBfin : volume B≠∞)
    (hclear : ∀ x∈HardyDiskArea.annulus (3/5) 1 \ B,
      ArrangementClear inwardNormal bigClearance (WithLp.ofLp (HardyFacetPartition.graph a b c d x))) :
    (4/5)*Real.pi-(2:ℝ)^(-15:ℤ)-(5/3)*volume.real B≤(slopeCount:ℝ)*mesh^2 := by
  let K := HardyDiskArea.annulus (3/5) 1
  have hK := HardyDiskArea.annulus_measurable (3/5) 1
  have hKfin := annulus_finite (3/5) 1
  have hfull := actual_cap_area
  rw [HardyFacetPartition.sloping_area_integral a b c d abc_unit c_neg K hK hKfin] at hfull
  have hloss := area_loss K B hK hB hKfin hBfin
  have hcount := slopeCount_area (K \ B) (hK.diff hB) (fun x hx => cap_norm_bound _ hx.1) hclear
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hcount
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sq_nonneg _),← measureReal_def,
      HardyFacetPartition.sloping_area_integral a b c d abc_unit c_neg (K \ B) (hK.diff hB)
        (measure_ne_top_of_subset sdiff_subset hKfin)] at hr
  linarith

open HardySphericalGraphArea in
theorem good_count_lower (B : Set Plane) (hB : MeasurableSet B) (hBfin : volume B≠∞)
    (hclear : ∀ x∈HardyDiskArea.annulus (3/5) (3/4) \ B,
      ArrangementClear inwardNormal bigClearance (WithLp.ofLp (HardyFacetPartition.graph a b c d x))) :
    (3/10)*Real.pi-(2:ℝ)^(-15:ℤ)-(5/3)*volume.real B≤(goodCount:ℝ)*mesh^2 := by
  let K := HardyDiskArea.annulus (3/5) (3/4)
  have hK := HardyDiskArea.annulus_measurable (3/5) (3/4)
  have hKfin := annulus_finite (3/5) (3/4)
  have hfull := actual_good_area
  rw [HardyFacetPartition.sloping_area_integral a b c d abc_unit c_neg K hK hKfin] at hfull
  have hloss := area_loss K B hK hB hKfin hBfin
  have hcount := goodCount_area (K \ B) (hK.diff hB) sdiff_subset hclear
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hcount
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sq_nonneg _),← measureReal_def,
      HardyFacetPartition.sloping_area_integral a b c d abc_unit c_neg (K \ B) (hK.diff hB)
        (measure_ne_top_of_subset sdiff_subset hKfin)] at hr
  linarith

theorem flat_count_lower (K B : Set Plane) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hKfin : volume K≠∞) (hBfin : volume B≠∞)
    (hvol : 4-Real.pi*(4/5+3*(2:ℝ)^(-22:ℤ))^2≤volume.real K)
    (hflat : ∀ x∈K \ B, ∃ i : I, 0≤eval (sphericalPlane (inwardNormal i)) (lift x))
    (hclear : ∀ x∈K \ B, ArrangementClear inwardNormal bigClearance (lift x)) :
    4-Real.pi*(4/5+3*(2:ℝ)^(-22:ℤ))^2-volume.real B≤(flatCount:ℝ)*mesh^2 := by
  have hcount := flatCount_area (K \ B) (hK.diff hB) hflat hclear
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hcount
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sq_nonneg _),← measureReal_def] at hr
  have hsplit := measureReal_sdiff_add_inter (μ := volume) (s := K) hB hKfin
  have hmono := measureReal_mono (μ := volume) (show K∩B⊆B from inter_subset_right) hBfin
  linarith

def weightedCount : ℝ :=
  (flatCount:ℝ)+(4/5)*(slopeCount:ℝ)+(4/5)*(2:ℝ)^(-10:ℤ)*(goodCount:ℝ)

def certifiedZ : ℝ :=
  Real.exp (-(2:ℝ)^(-20:ℤ))*((2:ℝ)^(-256:ℤ))^2*weightedCount

/-- Exact scalar certificate from the three actual site-count inequalities.
Each geometric trimming loss is bounded by the strip union's area. -/
theorem weighted_branching (loss : ℝ) (_hloss : 0≤loss) (hloss' : loss≤(2:ℝ)^(-102:ℤ))
    (hflat : 4-Real.pi*(4/5+3*(2:ℝ)^(-22:ℤ))^2-loss≤(flatCount:ℝ)*mesh^2)
    (hs : (4/5)*Real.pi-(2:ℝ)^(-15:ℤ)-(5/3)*loss≤(slopeCount:ℝ)*mesh^2)
    (hg : (3/10)*Real.pi-(2:ℝ)^(-15:ℤ)-(5/3)*loss≤(goodCount:ℝ)*mesh^2) :
    1+(2:ℝ)^(-13:ℤ)<certifiedZ := by
  have h1 := mul_le_mul_of_nonneg_left hs (by norm_num : 0≤(4/5:ℝ))
  have h2 := mul_le_mul_of_nonneg_left hg (by positivity : 0≤(4/5:ℝ)*(2:ℝ)^(-10:ℤ))
  have htarget : 4-Real.pi*(4/5+3*(2:ℝ)^(-22:ℤ))^2
       + (4/5)*(4/5*Real.pi-(2:ℝ)^(-15:ℤ))
       + (4/5)*(3/10*Real.pi-(2:ℝ)^(-15:ℤ))*(2:ℝ)^(-10:ℤ)
       -(2:ℝ)^(-100:ℤ) ≤ weightedCount*mesh^2 := by
    -- The stronger actual strip loss below 2^-102 is enough here.
    unfold weightedCount
    norm_num at hflat h1 h2 hloss' ⊢
    linarith
  have hπ : 3≤Real.pi := by
    have h := Real.sin_lt (show 0<Real.pi/6 by positivity)
    rw [Real.sin_pi_div_six] at h
    linarith
  have hbase := HardySphereCertificate.branching_with_area_slack Real.pi hπ
  have hfac : 0≤Real.exp (-(2:ℝ)^(-20:ℤ))/(4*(1+(2:ℝ)^(-20:ℤ))^2) := by positivity
  have hfinal := mul_le_mul_of_nonneg_left htarget hfac
  apply hbase.trans_le
  calc
    _ ≤ _ := hfinal
    _ = certifiedZ := by
      unfold certifiedZ mesh
      ring

theorem in_Q_of_disk (x : Plane) (hx : ‖x‖≤4/5) : x∈HardyTemplateStrips.Q := by
  have h0 : |x 0|≤4/5 := (PiLp.norm_apply_le x 0).trans hx
  have h1 : |x 1|≤4/5 := (PiLp.norm_apply_le x 1).trans hx
  exact ⟨⟨by linarith [(abs_le.mp h0).1],by linarith [(abs_le.mp h0).2]⟩,
    ⟨by linarith [(abs_le.mp h1).1],by linarith [(abs_le.mp h1).2]⟩⟩

open HardySphericalGraphArea in
theorem cap_clear_actual (v : ℝ) (x : Plane)
    (hx : x∈HardyDiskArea.annulus (3/5) v \ HardyTemplateStrips.badSet HardyTemplateStrips.width) :
    ArrangementClear inwardNormal bigClearance (WithLp.ofLp (HardyFacetPartition.graph a b c d x)) :=
  HardyTemplateStrips.outside_bad_clear_raw x (in_Q_of_disk x (cap_norm_bound _ hx.1))
    HardyTemplateStrips.width bigClearance le_rfl hx.2 _ rfl rfl

theorem actual_cap_count :
    (4/5)*Real.pi-(2:ℝ)^(-15:ℤ)-(5/3)*volume.real (HardyTemplateStrips.badSet HardyTemplateStrips.width)
      ≤ (slopeCount:ℝ)*mesh^2 :=
  cap_count_lower _ (HardyTemplateStrips.badSet_measurable _) HardyTemplateStrips.badSet_finite
    (fun x hx => cap_clear_actual 1 x hx)

theorem actual_good_count :
    (3/10)*Real.pi-(2:ℝ)^(-15:ℤ)-(5/3)*volume.real (HardyTemplateStrips.badSet HardyTemplateStrips.width)
      ≤ (goodCount:ℝ)*mesh^2 :=
  good_count_lower _ (HardyTemplateStrips.badSet_measurable _) HardyTemplateStrips.badSet_finite
    (fun x hx => cap_clear_actual (3/4) x hx)

theorem actual_strip_small :
    volume.real (HardyTemplateStrips.badSet HardyTemplateStrips.width)≤(2:ℝ)^(-102:ℤ) := by
  have h := HardyTemplateStrips.badSet_loss
  change (5/3:ℝ)*volume.real (HardyTemplateStrips.badSet HardyTemplateStrips.width)<_ at h
  have hn : 0≤volume.real (HardyTemplateStrips.badSet HardyTemplateStrips.width) := ENNReal.toReal_nonneg
  exact (by linarith only [hn] : volume.real (HardyTemplateStrips.badSet HardyTemplateStrips.width)≤(5/3)*volume.real (HardyTemplateStrips.badSet HardyTemplateStrips.width)).trans h.le

abbrev Site := RetainedSites inwardNormal
abbrev LabelFiber (l : Option I) := {k : KIndex // retained inwardNormal l k}

local instance : Finite Site :=
  retained_sites_finite inwardNormal inwardNormal_unit inwardNormal_pos normalIndexZero inwardNormal_zero
local instance : Fintype Site := Fintype.ofFinite _
local instance (l : Option I) : Finite (LabelFiber l) := facet_retained_finite l
local instance (l : Option I) : Fintype (LabelFiber l) := Fintype.ofFinite _

def siteEquiv : Site ≃ Σ l : Option I, LabelFiber l where
  toFun j := ⟨j.val.1,⟨j.val.2,j.property⟩⟩
  invFun j := ⟨(j.1,j.2.val),j.2.property⟩
  left_inv j := by cases j; rfl
  right_inv j := by cases j; rfl

theorem fiber_card (l : Option I) : Fintype.card (LabelFiber l)=(facetSites l).card := by
  let e : LabelFiber l ≃ (facetSites l) :=
    { toFun := fun j => ⟨j.val,(Set.Finite.mem_toFinset _).mpr j.property⟩
      invFun := fun j => ⟨j.val,(Set.Finite.mem_toFinset _).mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]

def labelWeight : Option I → ℝ
  | none => 1
  | some i => 4/5 + if inwardNormal i 2≤4/5 then (4/5)*(2:ℝ)^(-10:ℤ) else 0

def siteWeight (j : Site) : ℝ := labelWeight j.val.1

open HardySphericalGraphArea in
theorem labelWeight_slope (i : Index) :
    labelWeight (some (normalIndex i))=4/5+
      if -c i≤4/5 then (4/5)*(2:ℝ)^(-10:ℤ) else 0 := by
  unfold labelWeight
  have he : -c i=inwardNormal (normalIndex i) 2 := by
    unfold c outward
    simp
  rw [he]

/-- Count expression equals the weighted sum over the actual retained subtype. -/
theorem weightedCount_eq_sum : weightedCount=∑ j : Site, siteWeight j := by
  classical
  have hsum : (∑ j : Site, siteWeight j) =
      ∑ j : Sigma LabelFiber, labelWeight j.1 := by
    exact Fintype.sum_equiv siteEquiv _ _ (fun j => rfl)
  rw [hsum,Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fiber_card]
  rw [Fintype.sum_option]
  simp only [labelWeight,mul_one]
  have hconv : (∑ j : I, ((facetSites (some j)).card:ℝ)*
      (4/5 + if inwardNormal j 2≤4/5 then (4/5)*(2:ℝ)^(-10:ℤ) else 0)) =
      ∑ i : HardySphericalGraphArea.Index, ((facetSites (some (HardySphericalGraphArea.normalIndex i))).card:ℝ)*
      (4/5+if -HardySphericalGraphArea.c i≤4/5 then (4/5)*(2:ℝ)^(-10:ℤ) else 0) := by
    apply Fintype.sum_equiv (Fintype.equivFin I)
    intro j
    have hj : HardySphericalGraphArea.normalIndex ((Fintype.equivFin I) j)=j := by simp [HardySphericalGraphArea.normalIndex]
    have he : -HardySphericalGraphArea.c ((Fintype.equivFin I) j)=inwardNormal j 2 := by
      unfold HardySphericalGraphArea.c HardySphericalGraphArea.outward
      simp [hj]
    rw [hj,he]
  rw [hconv]
  unfold weightedCount flatCount slopeCount goodCount
  push_cast
  simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  have he : (∑ i : HardySphericalGraphArea.Index,
    ((facetSites (some (HardySphericalGraphArea.normalIndex i))).card:ℝ) *
      (if -HardySphericalGraphArea.c i≤4/5 then (4/5)*(2:ℝ)^(-10:ℤ) else 0)) =
    (∑ i : HardySphericalGraphArea.Index,
      if -HardySphericalGraphArea.c i≤4/5 then ((facetSites (some (HardySphericalGraphArea.normalIndex i))).card:ℝ) else 0)*
      ((4/5)*(2:ℝ)^(-10:ℤ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [he]
  ring

def lambda : ℝ := (2:ℝ)^(-256:ℤ)

def labelCost : Option I → ℝ
  | none => Real.log (1/lambda)+(2:ℝ)^(-20:ℤ)
  | some i => Real.log (1/lambda)+Real.log (5/4)+(2:ℝ)^(-20:ℤ)-
      if inwardNormal i 2≤4/5 then (2:ℝ)^(-10:ℤ) else 0

def siteCost (j : Site) : ℝ := labelCost j.val.1

def actualZ : ℝ := ∑ j : Site, lambda*Real.exp (-(siteCost j))

theorem site_weight_le_cost (j : Site) :
    Real.exp (-(2:ℝ)^(-20:ℤ))*lambda^2*siteWeight j≤
      lambda*Real.exp (-(siteCost j)) := by
  have hl : 0<lambda := by unfold lambda; positivity
  have he : Real.exp (-Real.log (1/lambda))=lambda := by
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    simp
  unfold siteWeight siteCost
  cases h : j.val.1 with
  | none =>
    simp only [labelWeight,labelCost,neg_add_rev,Real.exp_add]
    rw [he]
    ring_nf
    exact le_rfl
  | some i =>
    have hlog : Real.exp (-Real.log (5/4:ℝ))=4/5 := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
    by_cases hg : inwardNormal i 2≤4/5
    · simp only [labelWeight,labelCost,hg,ite_true]
      rw [show -(Real.log (1/lambda)+Real.log (5/4)+(2:ℝ)^(-20:ℤ)-(2:ℝ)^(-10:ℤ))=
        -Real.log (1/lambda)+ -Real.log (5/4)+ -(2:ℝ)^(-20:ℤ)+(2:ℝ)^(-10:ℤ) by ring]
      rw [Real.exp_add,Real.exp_add,Real.exp_add,he,hlog]
      have h := Real.add_one_le_exp ((2:ℝ)^(-10:ℤ))
      have hh := mul_le_mul_of_nonneg_left h (show 0≤Real.exp (-(2:ℝ)^(-20:ℤ))*lambda^2*(4/5) by positivity)
      ring_nf at hh ⊢
      exact hh
    · simp only [labelWeight,labelCost,hg,ite_false,add_zero,sub_zero]
      rw [show -(Real.log (1/lambda)+Real.log (5/4)+(2:ℝ)^(-20:ℤ))=
        -Real.log (1/lambda)+ -Real.log (5/4)+ -(2:ℝ)^(-20:ℤ) by ring]
      rw [Real.exp_add,Real.exp_add,he,hlog]
      ring_nf
      exact le_rfl

theorem actualZ_ge_certified : certifiedZ≤actualZ := by
  unfold certifiedZ actualZ
  rw [weightedCount_eq_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => site_weight_le_cost j)

theorem nonempty_from_certificate (hz : 1+(2:ℝ)^(-13:ℤ)<certifiedZ) : Nonempty Site := by
  by_contra! h
  have he : (∑ j : Site, siteWeight j)=0 := Fintype.sum_empty _
  rw [certifiedZ,weightedCount_eq_sum,he,mul_zero] at hz
  norm_num at hz

theorem actual_flat_count :
    4-Real.pi*(4/5+3*(2:ℝ)^(-22:ℤ))^2-volume.real (HardyTemplateStrips.badSet HardyTemplateStrips.width)
      ≤ (flatCount:ℝ)*mesh^2 := by
  apply flat_count_lower HardyTemplateStrips.flatFootprint (HardyTemplateStrips.badSet HardyTemplateStrips.width)
    HardyTemplateStrips.flatFootprint_measurable (HardyTemplateStrips.badSet_measurable _)
  · apply measure_ne_top_of_subset (show HardyTemplateStrips.flatFootprint⊆HardyTemplateStrips.Q from sdiff_subset)
    rw [HardyTemplateStrips.Q_volume]
    norm_num
  · exact HardyTemplateStrips.badSet_finite
  · exact HardyTemplateStrips.flatFootprint_area
  · intro x hx
    have hr : HardyTemplateStrips.outerRadius<‖x‖ := by
      simpa [Metric.mem_closedBall,dist_zero_right,not_le] using hx.1.2
    exact (HardyTemplateStrips.flat_witness_raw x hx.1.1 hr.le).2
  · intro x hx
    exact HardyTemplateStrips.outside_bad_clear_raw x hx.1.1 HardyTemplateStrips.width bigClearance le_rfl hx.2 _ rfl rfl

theorem actual_certifiedZ : 1+(2:ℝ)^(-13:ℤ)<certifiedZ :=
  weighted_branching _ ENNReal.toReal_nonneg actual_strip_small actual_flat_count actual_cap_count actual_good_count

theorem literal_retained_nonempty : Nonempty (RetainedSites inwardNormal) :=
  nonempty_from_certificate actual_certifiedZ

/-- The actual literal spherical-template branching sum has strict gain. -/
theorem literal_branching_gain : 1+(2:ℝ)^(-13:ℤ)<actualZ :=
  actual_certifiedZ.trans_le actualZ_ge_certified

#print axioms actual_flat_count
#print axioms actual_certifiedZ
#print axioms literal_retained_nonempty
#print axioms literal_branching_gain
#print axioms weightedCount_eq_sum
#print axioms site_weight_le_cost
#print axioms actualZ_ge_certified
#print axioms nonempty_from_certificate
#print axioms actual_cap_count
#print axioms actual_good_count
#print axioms actual_strip_small
#print axioms factor_upper
#print axioms area_loss
#print axioms cap_count_lower
#print axioms good_count_lower
#print axioms flat_count_lower
#print axioms weighted_branching
#print axioms literal_plane_crosswalk
#print axioms active_graph_safe
#print axioms active_cell_count
#print axioms slopeCount_area
#print axioms goodCount_area
#print axioms flatCount_area
#print axioms chart_isometry
#print axioms chart_lattice
#print axioms chart_plane
#print axioms chart_onto_plane
#print axioms clear_margin_transfer
#print axioms arrangement_transfer
#print axioms safe_chart_round
#print axioms safe_area_count
end
end HardyBranchingCertificate

end AvkhadievHardyProblem8
