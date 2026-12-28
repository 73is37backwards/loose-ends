module
public import problems.avkhadiev_hardy_problem8.lean.HardySphericalGraphArea
public import problems.avkhadiev_hardy_problem8.lean.HardyStripArea
public import problems.avkhadiev_hardy_problem8.lean.HardySphereCertificate
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric MeasureTheory Measure
open HardyRetainedPrisms
open scoped ENNReal BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
namespace HardyTemplateStrips
noncomputable section

local instance : Finite NormalIndices := normalIndices_finite
local instance : Fintype NormalIndices := Fintype.ofFinite _
local instance : Nonempty NormalIndices := ⟨normalIndexZero⟩

abbrev Plane := HardySphericalGraph.Plane
abbrev Space := HardySphericalGraph.Space
abbrev V := Fin 3 → ℝ

def Q : Set Plane := {x | x 0 ∈ Icc (-1:ℝ) 1 ∧ x 1 ∈ Icc (-1:ℝ) 1}

def eta : ℝ := (2:ℝ)^(-22:ℤ)
def width : ℝ := 110*(2:ℝ)^12*(2:ℝ)^(-256:ℤ)
def outerRadius : ℝ := 4/5+3*eta

def lift (x : Plane) (z : ℝ) : V := ![x 0,x 1,z]

theorem Q_measurable : MeasurableSet Q := by
  change MeasurableSet ((fun x : Plane => x 0) ⁻¹' Icc (-1:ℝ) 1 ∩ (fun x : Plane => x 1) ⁻¹' Icc (-1:ℝ) 1)
  apply MeasurableSet.inter
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable measurableSet_Icc
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable measurableSet_Icc

theorem Q_volume : volume Q = 4 := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ => Icc (-1:ℝ) 1)
  have he : Q = WithLp.ofLp ⁻¹' S := by
    ext x
    constructor
    · intro hx
      apply Set.mem_pi.mpr
      intro i _
      fin_cases i
      · exact hx.1
      · exact hx.2
    · intro hx
      exact ⟨Set.mem_pi.mp hx 0 trivial,Set.mem_pi.mp hx 1 trivial⟩
  rw [he, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage]
  · change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))) S = 4
    unfold S
    rw [Measure.pi_pi]
    norm_num [Real.volume_Icc,Fin.prod_univ_two]
  · exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).nullMeasurableSet

theorem normal_count_bound : Fintype.card NormalIndices ≤ (2^26+1)^2 := by
  let S : Finset ℤ := Finset.Icc (-(2^25:ℤ)) (2^25:ℤ)
  let f : NormalIndices → ↥S × ↥S := fun i =>
    ⟨⟨i.val.1, by
      have hh := (HardySphereNormals.grid_index_bound i.val.1 i.val.2 i.property).1
      exact Finset.mem_Icc.mpr (abs_le.mp hh)⟩,
     ⟨i.val.2, by
      have hh := (HardySphereNormals.grid_index_bound i.val.1 i.val.2 i.property).2
      exact Finset.mem_Icc.mpr (abs_le.mp hh)⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : ↥S × ↥S => z.1.val) h
    · exact congrArg (fun z : ↥S × ↥S => z.2.val) h
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_coe] at h
  have hc : S.card=2^26+1 := by unfold S; rw [Int.card_Icc]; norm_num
  rw [hc] at h
  simpa only [pow_two] using h

/-- All potential lines, including zero slope comparisons (empty strips). -/
abbrev ArrangementIndex := NormalIndices ⊕ ((NormalIndices × NormalIndices) ⊕ Fin 4)

def arrangement : ArrangementIndex → HardyRetainedPrisms.Plane
  | Sum.inl i => sphericalPlane (inwardNormal i)
  | Sum.inr (Sum.inl ij) => diff (sphericalPlane (inwardNormal ij.1)) (sphericalPlane (inwardNormal ij.2))
  | Sum.inr (Sum.inr j) => ![⟨1,0,1⟩,⟨1,0,-1⟩,⟨0,1,1⟩,⟨0,1,-1⟩] j

theorem arrangement_count : Fintype.card ArrangementIndex < 2^110 := by
  apply (HardySphereCertificate.finite_arrangement_count (Fintype.card NormalIndices)
    (Fintype.card ArrangementIndex) normal_count_bound _).2
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring_nf
  omega

/-- The nondegenerate line strip includes all points at distance at most w,
while zero-slope affine equations contribute the empty set. -/
def badStrip (L : HardyRetainedPrisms.Plane) (w : ℝ) : Set Plane :=
  if 0 < slopeNorm L then {x | x ∈ Q ∧ |eval L (lift x 0)| ≤ w*slopeNorm L} else ∅

theorem badStrip_measurable (L : HardyRetainedPrisms.Plane) (w : ℝ) : MeasurableSet (badStrip L w) := by
  unfold badStrip
  split_ifs
  · change MeasurableSet (Q ∩ {x | |eval L (lift x 0)| ≤ w*slopeNorm L})
    apply Q_measurable.inter
    apply measurableSet_le _ measurable_const
    unfold eval lift
    fun_prop
  · exact MeasurableSet.empty

theorem badStrip_area (L : HardyRetainedPrisms.Plane) (w : ℝ) (hw : 0 ≤ w) :
    volume (badStrip L w) ≤ ENNReal.ofReal (8*w) := by
  by_cases h : 0 < slopeNorm L
  · let r := slopeNorm L
    let a := L.A/r
    let b := L.B/r
    let c := -L.C/r
    have hr : 0 < r := h
    have hu : a^2+b^2=1 := by
      unfold a b
      field_simp [hr.ne']
      exact (slopeNorm_sq L).symm
    let S : Set (Fin 2 → ℝ) := {x | x 0 ∈ Icc (-1:ℝ) 1 ∧ x 1 ∈ Icc (-1:ℝ) 1 ∧ |a*x 0+b*x 1-c|≤w}
    have he : badStrip L w = WithLp.ofLp ⁻¹' S := by
      ext x
      simp only [badStrip,ite_eq_left h,Set.mem_ofPred_eq,Set.mem_preimage,S, Q]
      have hh : a*x 0+b*x 1-c = (eval L (lift x 0))/r := by
        unfold a b c eval lift
        field_simp [hr.ne']
        simp
      rw [hh,abs_div,abs_of_pos hr,div_le_iff₀ hr]
      tauto
    have hS : MeasurableSet S := by
      change MeasurableSet ((fun x : Fin 2 → ℝ => x 0) ⁻¹' Icc (-1:ℝ) 1 ∩ ((fun x : Fin 2 → ℝ => x 1) ⁻¹' Icc (-1:ℝ) 1 ∩ {x | |a*x 0+b*x 1-c|≤w}))
      refine (measurable_pi_apply 0 measurableSet_Icc).inter ((measurable_pi_apply 1 measurableSet_Icc).inter ?_)
      exact measurableSet_le (by fun_prop) measurable_const
    rw [he,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS.nullMeasurableSet]
    exact HardyStripArea.coordinate_strip_area a b c w hw hu
  · simp [badStrip,h]

def badSet (w : ℝ) : Set Plane := ⋃ i : ArrangementIndex, badStrip (arrangement i) w

theorem badSet_measurable (w : ℝ) : MeasurableSet (badSet w) :=
  MeasurableSet.iUnion (fun _ => badStrip_measurable _ _)

theorem badSet_area (w : ℝ) (hw : 0 ≤ w) :
    volume (badSet w) ≤ (Fintype.card ArrangementIndex : ℝ≥0∞)*ENNReal.ofReal (8*w) := by
  unfold badSet
  calc
    _ ≤ ∑' i : ArrangementIndex, volume (badStrip (arrangement i) w) := measure_iUnion_le _
    _ ≤ ∑' _ : ArrangementIndex, ENNReal.ofReal (8*w) := tsum_le_tsum (fun _ => badStrip_area _ _ hw)
    _ = _ := by rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem outside_bad_clear (x : Plane) (hx : x∈Q) (w M z : ℝ) (hMw : M≤w)
    (hb : x∉badSet w) : ArrangementClear inwardNormal M (lift x z) := by
  have hl (j : ArrangementIndex) : clear M (arrangement j) (lift x z) := by
    by_cases h : 0 < slopeNorm (arrangement j)
    · have hnot : x ∉ badStrip (arrangement j) w := fun hh => hb (mem_iUnion.mpr ⟨j,hh⟩)
      simp only [badStrip,ite_eq_left h,mem_ofPred_eq,hx,true_and,not_le] at hnot
      unfold clear
      have he : eval (arrangement j) (lift x z)=eval (arrangement j) (lift x 0) := rfl
      rw [he]
      exact (mul_le_mul_of_nonneg_right hMw h.le).trans hnot.le
    · have hz : slopeNorm (arrangement j)=0 := le_antisymm (le_of_not_gt h) (slopeNorm_nonneg _)
      simp [clear,hz]
  refine ⟨fun i => hl (Sum.inl i), fun i j => hl (Sum.inr (Sum.inl (i,j))),?_,?_⟩
  · have h0 := hl (Sum.inr (Sum.inr (0:Fin 4)))
    have h1 := hl (Sum.inr (Sum.inr (1:Fin 4)))
    have hs0 : slopeNorm (arrangement (Sum.inr (Sum.inr (0:Fin 4))))=1 := by norm_num [arrangement,slopeNorm]
    have hs1 : slopeNorm (arrangement (Sum.inr (Sum.inr (1:Fin 4))))=1 := by norm_num [arrangement,slopeNorm]
    rw [clear,hs0,mul_one] at h0
    rw [clear,hs1,mul_one] at h1
    change M ≤ |1*x 0+0*x 1+1| at h0
    change M ≤ |1*x 0+0*x 1+(-1)| at h1
    rw [one_mul,zero_mul,add_zero,abs_of_nonneg (by linarith [hx.1.1])] at h0
    rw [one_mul,zero_mul,add_zero,abs_of_nonpos (by linarith [hx.1.2])] at h1
    change -1+M ≤ x 0 ∧ x 0 ≤ 1-M
    constructor <;> linarith
  · have h0 := hl (Sum.inr (Sum.inr (2:Fin 4)))
    have h1 := hl (Sum.inr (Sum.inr (3:Fin 4)))
    have hs0 : slopeNorm (arrangement (Sum.inr (Sum.inr (2:Fin 4))))=1 := by norm_num [arrangement,slopeNorm]
    have hs1 : slopeNorm (arrangement (Sum.inr (Sum.inr (3:Fin 4))))=1 := by norm_num [arrangement,slopeNorm]
    rw [clear,hs0,mul_one] at h0
    rw [clear,hs1,mul_one] at h1
    change M ≤ |0*x 0+1*x 1+1| at h0
    change M ≤ |0*x 0+1*x 1+(-1)| at h1
    rw [one_mul,zero_mul,zero_add,abs_of_nonneg (by linarith [hx.2.1])] at h0
    rw [one_mul,zero_mul,zero_add,abs_of_nonpos (by linarith [hx.2.2])] at h1
    change -1+M ≤ x 1 ∧ x 1 ≤ 1-M
    constructor <;> linarith

theorem outside_bad_clear_raw (x : Plane) (hx : x∈Q) (w M : ℝ) (hMw : M≤w)
    (hb : x∉badSet w) (Y : V) (hY0 : Y 0=x 0) (hY1 : Y 1=x 1) :
    ArrangementClear inwardNormal M Y := by
  have he : Y = lift x (Y 2) := by
    funext j
    fin_cases j
    · exact hY0
    · exact hY1
    · rfl
  rw [he]
  exact outside_bad_clear x hx w M (Y 2) hMw hb

theorem badSet_loss :
    (5/3:ℝ)*(volume (badSet width)).toReal < (2:ℝ)^(-102:ℤ) := by
  have hw : 0 ≤ width := by unfold width; positivity
  have hc : (Fintype.card ArrangementIndex : ℝ) < 2^110 := by
    exact_mod_cast arrangement_count
  have h := badSet_area width hw
  have hfin : (Fintype.card ArrangementIndex : ℝ≥0∞)*ENNReal.ofReal (8*width) ≠ ⊤ := by finiteness
  have hh := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤5/3)
  calc
    _ ≤ (5/3:ℝ)*(Fintype.card ArrangementIndex:ℝ)*(8*width) := by linarith
    _ < (5/3:ℝ)*2^110*(8*width) := by gcongr; unfold width; positivity
    _ < _ := by norm_num [width]

theorem badSet_finite : volume (badSet width) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by finiteness) (badSet_area width (by unfold width; positivity))

theorem factor_upper (x : Plane) :
    HardyFacetPartition.factor HardySphericalGraphArea.a HardySphericalGraphArea.b
      HardySphericalGraphArea.c HardySphericalGraphArea.d x ≤ 5/3 := by
  open HardySphericalGraphArea in
  obtain hf | ⟨i,hi⟩ := HardyFacetPartition.partition_covers a b c d x
  · unfold HardyFacetPartition.factor
    have hz : ∀ i : Index, x ∉ HardyFacetPartition.activeCell a b c d i := by
      intro i hi
      exact Set.disjoint_left.mp (HardyFacetPartition.active_flat_disjoint a b c d i) hi hf
    simp [hz]
    norm_num
  · rw [HardyFacetPartition.factor_active a b c d hi]
    have hq : (3/5:ℝ) ≤ -c i := by linarith [c_down i]
    rw [← one_div,div_le_iff₀ (by linarith : 0 < -c i)]
    linarith

theorem slope_loss :
    (∫ x in badSet width, HardyFacetPartition.factor HardySphericalGraphArea.a
      HardySphericalGraphArea.b HardySphericalGraphArea.c HardySphericalGraphArea.d x) <
      (2:ℝ)^(-102:ℤ) := by
  have hf := HardyFacetPartition.factor_integrable HardySphericalGraphArea.a
    HardySphericalGraphArea.b HardySphericalGraphArea.c HardySphericalGraphArea.d
    (badSet width) badSet_finite
  have hh := setIntegral_mono_on hf (integrableOn_const (C:=(5/3:ℝ)) badSet_finite)
    (badSet_measurable width) (fun x _ => factor_upper x)
  rw [setIntegral_const,smul_eq_mul] at hh
  exact hh.trans_lt (by simpa only [measureReal_def,mul_comm] using badSet_loss)


/-- Outside the slightly expanded footprint disk in Q, an actual grid
supporting plane has nonnegative height. The 3η radial increment dominates
the η-net error by the explicit bound ||(x,-3/5)||≤2. -/
theorem flat_normal_witness (x : Plane) (hx : x∈Q) (hr : outerRadius≤‖x‖) :
    ∃ n∈HardySphericalGraph.normals, 0≤HardySphericalGraph.planeHeight x n := by
  let ρ := ‖x‖
  let k := (4/5:ℝ)/ρ
  let u := HardySphericalGraph.vec (k • x) (-3/5)
  let v := HardySphericalGraph.vec x (-3/5)
  have he : 0 < eta := by unfold eta; positivity
  have hr0 : 0 < ρ := by unfold outerRadius at hr; linarith
  have hk : 0 < k := div_pos (by norm_num) hr0
  have hkr : k*ρ=4/5 := div_mul_cancel₀ _ hr0.ne'
  have hu : ‖u‖=1 := by
    have hh := HardySphericalGraph.norm_vec_sq (k • x) (-3/5)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk] at hh
    change ‖u‖^2=(k*ρ)^2+(-3/5)^2 at hh
    rw [hkr] at hh
    nlinarith [norm_nonneg u]
  have hu2 : u 2= -(3/5) := by change (-3:ℝ)/5 = -(3/5); ring
  obtain ⟨n,hn,hd⟩ := HardySphericalGraph.normals_net u hu (le_of_eq hu2)
  have hρsq : ρ^2=x 0^2+x 1^2 := by change ‖x‖^2=_; rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have hx0 : |x 0|≤1 := abs_le.mpr hx.1
  have hx1 : |x 1|≤1 := abs_le.mpr hx.2
  have hv : ‖v‖≤2 := by
    have hh := HardySphericalGraph.norm_vec_sq x (-3/5)
    change ‖v‖^2=ρ^2+(-3/5)^2 at hh
    have h0 := pow_le_pow_left₀ (abs_nonneg _) hx0 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hx1 2
    rw [sq_abs] at h0 h1
    nlinarith [norm_nonneg v]
  have hdot : HardySphericalGraph.dot3 v u = (4/5)*ρ+9/25 := by
    unfold HardySphericalGraph.dot3
    rw [Fin.sum_univ_three]
    change x 0*(k*x 0)+x 1*(k*x 1)+(-3/5)*(-3/5)=_
    calc
      _ = k*ρ^2+9/25 := by rw [hρsq]; ring
      _ = _ := by rw [pow_two,← mul_assoc,hkr]
  have hb : HardySphericalGraph.dot3 v u-HardySphericalGraph.dot3 v n ≤ 2*eta := by
    have hi := real_inner_le_norm v (u-n)
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three] at hi
    simp only [Pi.star_apply,star_trivial,PiLp.sub_apply] at hi
    have hi' : HardySphericalGraph.dot3 v u-HardySphericalGraph.dot3 v n ≤ ‖v‖*‖u-n‖ := by
      unfold HardySphericalGraph.dot3
      rw [Fin.sum_univ_three,Fin.sum_univ_three]
      change (u 0-n 0)*v 0+(u 1-n 1)*v 1+(u 2-n 2)*v 2≤_ at hi
      linarith only [hi]
    have hn' : ‖u-n‖≤eta := by rw [norm_sub_rev]; exact hd
    exact hi'.trans (mul_le_mul hv hn' (norm_nonneg _) (by norm_num))
  have hdpos : 1≤HardySphericalGraph.dot3 v n := by
    rw [hdot] at hb
    unfold outerRadius at hr
    linarith
  have hnp : 0 < -n 2 := by linarith [(HardySphericalGraph.normals_unit_down n hn).2]
  refine ⟨n,hn,?_⟩
  unfold HardySphericalGraph.dot3 at hdpos
  rw [Fin.sum_univ_three] at hdpos
  change 1≤x 0*n 0+x 1*n 1+(-3/5)*n 2 at hdpos
  unfold HardySphericalGraph.planeHeight
  have hh : -(3/5:ℝ)≤(n 0*x 0+n 1*x 1-1)/(-n 2) := (le_div_iff₀ hnp).2 (by nlinarith)
  linarith

theorem raw_plane_crosswalk (x : Plane) (z : ℝ) (i : HardySphericalGraphArea.Index) :
    eval (sphericalPlane (inwardNormal (HardySphericalGraphArea.normalIndex i))) (lift x z) =
      HardySphericalGraph.planeHeight x (HardySphericalGraphArea.outward i) := by
  unfold eval sphericalPlane lift HardySphericalGraph.planeHeight HardySphericalGraphArea.outward
  change -(inwardNormal (HardySphericalGraphArea.normalIndex i) 0) /
      inwardNormal (HardySphericalGraphArea.normalIndex i) 2*x 0+
    -(inwardNormal (HardySphericalGraphArea.normalIndex i) 1) /
      inwardNormal (HardySphericalGraphArea.normalIndex i) 2*x 1+
    (3/5-1/inwardNormal (HardySphericalGraphArea.normalIndex i) 2) = _
  simp only [PiLp.neg_apply,neg_neg]
  ring

theorem flat_witness_raw (x : Plane) (hx : x∈Q) (hr : outerRadius≤‖x‖) :
    OnFacet inwardNormal none (lift x 0) := by
  obtain ⟨n,hn,hp⟩ := flat_normal_witness x hx hr
  obtain ⟨i,hi⟩ := HardySphericalGraphArea.outward_onto n hn
  refine ⟨rfl,HardySphericalGraphArea.normalIndex i,?_⟩
  rw [raw_plane_crosswalk,hi]
  exact hp

theorem flat_witness_cell (x : Plane) (hx : x∈Q) (hr : outerRadius≤‖x‖) :
    x∈HardyFacetPartition.flatCell HardySphericalGraphArea.a HardySphericalGraphArea.b
      HardySphericalGraphArea.c HardySphericalGraphArea.d := by
  obtain ⟨n,hn,hp⟩ := flat_normal_witness x hx hr
  obtain ⟨i,hi⟩ := HardySphericalGraphArea.outward_onto n hn
  refine ⟨i,?_⟩
  rw [HardySphericalGraphArea.plane_crosswalk,hi]
  exact hp

def flatFootprint : Set Plane := Q \ closedBall 0 outerRadius

theorem flatFootprint_measurable : MeasurableSet flatFootprint :=
  Q_measurable.diff measurableSet_closedBall

theorem flatFootprint_flat (x : Plane) (hx : x∈flatFootprint) :
    x∈HardyFacetPartition.flatCell HardySphericalGraphArea.a HardySphericalGraphArea.b
      HardySphericalGraphArea.c HardySphericalGraphArea.d := by
  have hn : outerRadius<‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right,not_le] using (show x ∉ closedBall (0:Plane) outerRadius from hx.2)
  exact flat_witness_cell x hx.1 hn.le

theorem flatFootprint_area :
    4-Real.pi*outerRadius^2 ≤ (volume flatFootprint).toReal := by
  have hQ : volume Q≠⊤ := by rw [Q_volume]; norm_num
  have hB : volume (closedBall (0:Plane) outerRadius)≠⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_two]; finiteness
  have hb : (0:ℝ)≤outerRadius := by unfold outerRadius eta; positivity
  have hh := measureReal_sdiff_add_inter (μ:=(volume : Measure Plane))
    (s:=Q) (t:=closedBall 0 outerRadius) measurableSet_closedBall hQ
  have hm := ENNReal.toReal_mono hB (measure_mono (inter_subset_right :
    Q ∩ closedBall (0:Plane) outerRadius ⊆ closedBall 0 outerRadius))
  simp only [measureReal_def,Q_volume] at hh
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal Real.pi_pos.le,ENNReal.toReal_ofReal hb] at hm
  change (volume flatFootprint).toReal + (volume (Q ∩ closedBall (0:Plane) outerRadius)).toReal = (4:ℝ≥0∞).toReal at hh
  norm_num at hh
  linarith


end
end HardyTemplateStrips
#print axioms HardyTemplateStrips.Q_volume
#print axioms HardyTemplateStrips.normal_count_bound
#print axioms HardyTemplateStrips.arrangement_count
#print axioms HardyTemplateStrips.badStrip_area
#print axioms HardyTemplateStrips.badSet_area
#print axioms HardyTemplateStrips.outside_bad_clear

#print axioms HardyTemplateStrips.outside_bad_clear_raw
#print axioms HardyTemplateStrips.badSet_loss
#print axioms HardyTemplateStrips.factor_upper
#print axioms HardyTemplateStrips.slope_loss

#print axioms HardyTemplateStrips.flat_normal_witness
#print axioms HardyTemplateStrips.raw_plane_crosswalk
#print axioms HardyTemplateStrips.flat_witness_raw
#print axioms HardyTemplateStrips.flatFootprint_flat
#print axioms HardyTemplateStrips.flatFootprint_area

end AvkhadievHardyProblem8
