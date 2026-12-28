module
public import problems.avkhadiev_hardy_problem8.lean.HardyFacetArea

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Measure Set
open scoped ENNReal BigOperators
namespace HardyFacetPartition
open HardyFacetArea
noncomputable section

def slope (a b c d : ℝ) (x : Plane) : ℝ := d+(a*x 0+b*x 1)/(-c)

theorem slope_continuous (a b c d : ℝ) : Continuous (slope a b c d) := by
  unfold slope
  fun_prop

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

def plane (a b c d : ι → ℝ) (i : ι) (x : Plane) : ℝ :=
  slope (a i) (b i) (c i) (d i) x

def maxHeight (a b c d : ι → ℝ) (x : Plane) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => plane a b c d i x)

def templateHeight (a b c d : ι → ℝ) (x : Plane) : ℝ :=
  min 0 (maxHeight a b c d x)

def activeCell (a b c d : ι → ℝ) (i : ι) : Set Plane :=
  {x | plane a b c d i x < 0 ∧
    (∀ j, plane a b c d j x≤plane a b c d i x) ∧
    (∀ j, j < i → plane a b c d j x<plane a b c d i x)}

def flatCell (a b c d : ι → ℝ) : Set Plane :=
  {x | ∃ i, 0≤plane a b c d i x}

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] in
theorem plane_continuous (a b c d : ι → ℝ) (i : ι) :
    Continuous (plane a b c d i) := slope_continuous _ _ _ _

omit [Nonempty ι] in
theorem active_measurable (a b c d : ι → ℝ) (i : ι) :
    MeasurableSet (activeCell a b c d i) := by
  have heq : activeCell a b c d i =
      {x | plane a b c d i x<0} ∩
      (⋂ j, {x | plane a b c d j x≤plane a b c d i x}) ∩
      (⋂ j : {j : ι // j < i}, {x | plane a b c d j.1 x<plane a b c d i x}) := by
    ext x
    simp [activeCell,and_assoc]
  rw [heq]
  exact ((measurableSet_lt (plane_continuous a b c d i).measurable measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_le (plane_continuous a b c d j).measurable
      (plane_continuous a b c d i).measurable)).inter
    (MeasurableSet.iInter fun j => measurableSet_lt (plane_continuous a b c d j.1).measurable
      (plane_continuous a b c d i).measurable)

omit [LinearOrder ι] [Nonempty ι] in
theorem flat_measurable (a b c d : ι → ℝ) :
    MeasurableSet (flatCell a b c d) := by
  have heq : flatCell a b c d=⋃ i, {x | 0≤plane a b c d i x} := by
    ext x; simp [flatCell]
  rw [heq]
  exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const
    (plane_continuous a b c d i).measurable

omit [Fintype ι] [Nonempty ι] in
theorem active_disjoint (a b c d : ι → ℝ) {i j : ι} (hij : i≠j) :
    Disjoint (activeCell a b c d i) (activeCell a b c d j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hx.2.1 j)) (hy.2.2 i h)
  · exact (not_lt_of_ge (hy.2.1 i)) (hx.2.2 j h)

omit [Fintype ι] [Nonempty ι] in
theorem active_flat_disjoint (a b c d : ι → ℝ) (i : ι) :
    Disjoint (activeCell a b c d i) (flatCell a b c d) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨j,hj⟩ := hy
  exact (not_lt_of_ge (hj.trans (hx.2.1 j))) hx.1

theorem active_height (a b c d : ι → ℝ) {i : ι} {x : Plane}
    (hx : x∈activeCell a b c d i) : templateHeight a b c d x=plane a b c d i x := by
  have heq : maxHeight a b c d x=plane a b c d i x := by
    unfold maxHeight
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j _ => hx.2.1 j)
    · exact Finset.le_sup' (fun j => plane a b c d j x) (Finset.mem_univ i)
  unfold templateHeight
  rw [heq,min_eq_right hx.1.le]

omit [LinearOrder ι] in
theorem flat_height (a b c d : ι → ℝ) {x : Plane} (hx : x∈flatCell a b c d) :
    templateHeight a b c d x=0 := by
  obtain ⟨i,hi⟩ := hx
  have hmax : plane a b c d i x≤maxHeight a b c d x := by
    unfold maxHeight
    exact Finset.le_sup' (fun j => plane a b c d j x) (Finset.mem_univ i)
  exact min_eq_left (hi.trans hmax)

/-- Exact partition including ties: assign a point to the earliest active plane. -/
theorem partition_covers (a b c d : ι → ℝ) (x : Plane) :
    x∈flatCell a b c d ∨ ∃ i, x∈activeCell a b c d i := by
  classical
  by_cases hx : x∈flatCell a b c d
  · exact Or.inl hx
  right
  let S : Finset ι := Finset.univ.filter (fun i => ∀ j, plane a b c d j x≤plane a b c d i x)
  have hS : S.Nonempty := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j : ι => plane a b c d j x) Finset.univ_nonempty
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => hi j (Finset.mem_univ _)⟩⟩
  let i := S.min' hS
  have hi := Finset.min'_mem S hS
  have hmax : ∀ j, plane a b c d j x≤plane a b c d i x :=
    (Finset.mem_filter.mp hi).2
  refine ⟨i,?_,hmax,?_⟩
  · by_contra! h
    exact hx ⟨i,h⟩
  · intro j hj
    by_contra! h
    have hjS : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k => (hmax k).trans h⟩
    exact (not_le_of_gt hj) (Finset.min'_le S j hjS)

def graph (a b c d : ι → ℝ) (x : Plane) : Space :=
  WithLp.toLp 2 ![x 0,x 1,templateHeight a b c d x]

theorem graph_active_eq (a b c d : ι → ℝ) {i : ι} {x : Plane}
    (hx : x∈activeCell a b c d i) :
    graph a b c d x=graphPoint (a i) (b i) (c i) (d i) x := by
  unfold graph graphPoint
  rw [active_height a b c d hx]
  rfl

omit [LinearOrder ι] in
theorem graph_flat_eq (a b c d : ι → ℝ) {x : Plane}
    (hx : x∈flatCell a b c d) :
    graph a b c d x=graphPoint 0 0 (-1) 0 x := by
  unfold graph graphPoint
  rw [flat_height a b c d hx]
  simp

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] in
/-- All supporting-graph images over measurable horizontal sets are themselves
measurable, including in the intrinsic Hausdorff measure. -/
theorem graphPoint_measurable_image (a b c d : ℝ) (K : Set Plane) (hK : MeasurableSet K) :
    MeasurableSet (graphPoint a b c d '' K) := by
  let proj : Space → Plane := fun y => WithLp.toLp 2 ![y 0,y 1]
  have hp : Continuous proj := by
    unfold proj
    fun_prop
  have he : graphPoint a b c d '' K =
      {y : Space | y 2=slope a b c d (proj y)} ∩ proj ⁻¹' K := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh : proj (graphPoint a b c d x)=x := by
        ext i; fin_cases i <;> rfl
      exact ⟨by change slope a b c d x=_; rw [hh],by change proj (graphPoint a b c d x)∈K; rwa [hh]⟩
    · rintro ⟨hy,hk⟩
      refine ⟨proj y,hk,?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hy.symm
  rw [he]
  exact (measurableSet_eq_fun (by fun_prop : Measurable (fun y : Space => y 2))
    ((slope_continuous a b c d).comp hp).measurable).inter (hp.measurable hK)

/-- Exact sum of intrinsic facet areas over the negative (sloping) graph. -/
theorem sloping_area_sum (a b c d : ι → ℝ) (hu : ∀ i, (a i)^2+(b i)^2+(c i)^2=1)
    (hc : ∀ i, c i<0) (K : Set Plane) (hK : MeasurableSet K) :
    intrinsicArea Space (graph a b c d '' (K \ flatCell a b c d)) =
      ∑ i, ENNReal.ofReal ((-c i)⁻¹) * volume (K ∩ activeCell a b c d i) := by
  let T : ι → Set Space := fun i =>
    graphPoint (a i) (b i) (c i) (d i) '' (K ∩ activeCell a b c d i)
  have hTmeas : ∀ i, MeasurableSet (T i) := fun i =>
    graphPoint_measurable_image _ _ _ _ _ (hK.inter (active_measurable a b c d i))
  have hTdis : Set.PairwiseDisjoint (Set.univ : Set ι) T := by
    intro i _ j _ hij
    change Disjoint (T i) (T j)
    rw [Set.disjoint_left]
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy : x=y := by
      ext k
      fin_cases k
      · exact (congrArg (fun w : Space => w 0) he).symm
      · exact (congrArg (fun w : Space => w 1) he).symm
    exact Set.disjoint_left.mp (active_disjoint a b c d hij) hx.2 (hxy ▸ hy.2)
  have heq : graph a b c d '' (K \ flatCell a b c d) = ⋃ i, T i := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain hf | ⟨i,hi⟩ := partition_covers a b c d x
      · exact (hx.2 hf).elim
      · exact Set.mem_iUnion.mpr ⟨i,x,⟨hx.1,hi⟩,(graph_active_eq a b c d hi).symm⟩
    · intro hz
      obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨x,⟨hx.1,fun hf => Set.disjoint_left.mp (active_flat_disjoint a b c d i) hx.2 hf⟩,
        graph_active_eq a b c d hx.2⟩
  rw [heq,measure_iUnion (fun i j hij => hTdis (Set.mem_univ i) (Set.mem_univ j) hij) hTmeas,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact graph_area (a i) (b i) (c i) (d i) (hu i) (hc i) _ (hK.inter (active_measurable a b c d i))

/-- The area density on actual sloping cells, zero on the horizontal region. -/
def factor (a b c d : ι → ℝ) (x : Plane) : ℝ :=
  ∑ i, (activeCell a b c d i).indicator (fun _ => (-c i)⁻¹) x

omit [Nonempty ι] in
theorem factor_active (a b c d : ι → ℝ) {i : ι} {x : Plane}
    (hx : x∈activeCell a b c d i) : factor a b c d x=(-c i)⁻¹ := by
  classical
  unfold factor
  rw [Finset.sum_eq_single i]
  · simp [hx]
  · intro j _ hji
    have hn : x∉activeCell a b c d j := fun hj =>
      Set.disjoint_left.mp (active_disjoint a b c d hji.symm) hx hj
    simp [hn]
  · simp

omit [Nonempty ι] in
theorem factor_nonneg (a b c d : ι → ℝ) (hc : ∀ i, c i<0) (x : Plane) :
    0≤factor a b c d x := by
  classical
  unfold factor
  apply Finset.sum_nonneg
  intro i _
  by_cases hx : x∈activeCell a b c d i
  · simp [hx,(hc i).le]
  · simp [hx]

omit [Nonempty ι] in
theorem factor_integrable (a b c d : ι → ℝ) (K : Set Plane) (hK : volume K≠∞) :
    IntegrableOn (factor a b c d) K := by
  classical
  unfold factor
  apply integrable_finsetSum
  intro i _
  exact (integrableOn_const (C := (-c i)⁻¹) hK).indicator (active_measurable a b c d i)

/-- The finite weighted planar integral equals the actual intrinsic sloping area. -/
theorem sloping_area_integral (a b c d : ι → ℝ)
    (hu : ∀ i, (a i)^2+(b i)^2+(c i)^2=1)
    (hc : ∀ i, c i<0) (K : Set Plane) (hK : MeasurableSet K) (hKfin : volume K≠∞) :
    (intrinsicArea Space).real (graph a b c d '' (K \ flatCell a b c d)) =
      ∫ x in K, factor a b c d x := by
  classical
  rw [measureReal_def,sloping_area_sum a b c d hu hc K hK]
  have hfin : ∀ i, volume (K ∩ activeCell a b c d i)≠∞ :=
    fun i => measure_ne_top_of_subset inter_subset_left hKfin
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i))]
  have hf : ∀ i, IntegrableOn ((activeCell a b c d i).indicator fun _ => (-c i)⁻¹) K :=
    fun i => (integrableOn_const (C := (-c i)⁻¹) hKfin).indicator (active_measurable a b c d i)
  unfold factor
  rw [integral_finsetSum Finset.univ (fun i _ => hf i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (neg_nonneg.mpr (hc i).le)),
    integral_indicator (active_measurable a b c d i),setIntegral_const,
    measureReal_restrict_apply (active_measurable a b c d i),smul_eq_mul,inter_comm,measureReal_def]
  ring

#print axioms factor_active
#print axioms factor_nonneg
#print axioms factor_integrable
#print axioms sloping_area_integral
#print axioms active_measurable
#print axioms flat_measurable
#print axioms partition_covers
#print axioms active_height
#print axioms graphPoint_measurable_image
#print axioms sloping_area_sum
end
end HardyFacetPartition

end AvkhadievHardyProblem8
