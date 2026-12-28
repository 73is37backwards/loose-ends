module
public import problems.avkhadiev_hardy_problem8.lean.HardyRetainedPrisms
public import problems.avkhadiev_hardy_problem8.lean.HardySphereNormals
public import problems.avkhadiev_hardy_problem8.lean.HardySphereTravel
public import problems.avkhadiev_hardy_problem8.lean.HardySegmentTravel
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace
namespace HardyTemplateTravel
noncomputable section
set_option maxRecDepth 3000

open HardyIFSAttractor HardyRetainedPrisms
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Raw := Fin 3 → ℝ

def lift (x : Raw) : E := WithLp.toLp 2 x

def center : E := HardySphereNormals.axis (3/5)

def model {I : Type*} (N : I → Raw) : Set E :=
  {x | InComplement N (WithLp.ofLp x)}

def convexCore {I : Type*} (N : I → Raw) : Set E :=
  {x | ∀ i, eval (sphericalPlane (N i)) (WithLp.ofLp x) < x 2}

theorem dot_inner (u v : E) :
    dot3 (WithLp.ofLp u) (WithLp.ofLp v)=⟪u,v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  simp [dot3]
  ring

theorem unit_lift {m : Raw} (hm : dot3 m m=1) : ‖lift m‖=1 := by
  have hh : ‖lift m‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    unfold lift dot3 at *
    nlinarith
  nlinarith [norm_nonneg (lift m)]

theorem plane_iff_inner {m : Raw} (hmz : 0 < m 2) (x : E) :
    eval (sphericalPlane m) (WithLp.ofLp x) < x 2 ↔
      -1 < ⟪lift m,x-center⟫ := by
  rw [← dot_inner]
  change eval (sphericalPlane m) (WithLp.ofLp x)<x 2 ↔
      -1 < m 0*(x 0-0)+m 1*(x 1-0)+m 2*(x 2-3/5)
  unfold eval sphericalPlane
  change -(m 0)/(m 2)*x 0+ -(m 1)/(m 2)*x 1+(3/5-1/(m 2))<x 2 ↔ _
  constructor <;> intro h
  · have hh := mul_lt_mul_of_pos_right h hmz
    field_simp [hmz.ne'] at hh
    nlinarith
  · apply (lt_of_mul_lt_mul_right ?_ hmz.le)
    field_simp [hmz.ne']
    nlinarith

theorem model_closed {I : Type*} [Finite I] (N : I → Raw) : IsClosed (model N) := by
  have heq : model N =
      {x:E | x 2≤0} ∩ ⋃ i, {x:E | x 2≤eval (sphericalPlane (N i)) (WithLp.ofLp x)} := by
    ext x; simp [model,InComplement]
  rw [heq]
  apply IsClosed.inter
  · apply isClosed_le (by fun_prop) continuous_const
  · apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_le (by fun_prop)
    dsimp [eval]
    fun_prop

theorem model_nonempty {I : Type*} (N : I → Raw) (i : I) (hi : N i=e3) :
    model N |>.Nonempty := by
  refine ⟨HardySphereNormals.axis (-1),?_⟩
  change (-1:ℝ)≤0 ∧ ∃ j, (-1:ℝ)≤eval (sphericalPlane (N j)) _
  refine ⟨by norm_num,i,?_⟩
  rw [hi,spherePlane_e3]
  norm_num

theorem convexCore_convex {I : Type*} (N : I → Raw) (hmz : ∀ i,0 < N i 2) :
    Convex ℝ (convexCore N) := by
  intro x hx y hy a b ha hb hab i
  have hx' := (plane_iff_inner (hmz i) x).mp (hx i)
  have hy' := (plane_iff_inner (hmz i) y).mp (hy i)
  apply (plane_iff_inner (hmz i) _).2
  have hlin : a • x+b • y-center=a • (x-center)+b • (y-center) := by
    rw [smul_sub,smul_sub]
    nth_rw 1 [← one_smul ℝ center,← hab,add_smul]
    abel
  rw [hlin,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rcases eq_or_lt_of_le ha with h|h
  · rw [← h,zero_mul,zero_add]
    rw [← h,zero_add] at hab
    simpa [hab] using hy'
  · have hh1 := mul_lt_mul_of_pos_left hx' h
    have hh2 := mul_le_mul_of_nonneg_left hy'.le hb
    nlinarith

theorem convexCore_subset {I : Type*} (N : I → Raw) :
    convexCore N ⊆ (model N)ᶜ := by
  intro x hx hf
  obtain ⟨_,i,hi⟩ := hf
  exact (not_le_of_gt (hx i)) hi

/-- The actual unit ball about the depression center is inside the convex core. -/
theorem sphere_ball_core {I : Type*} (N : I → Raw)
    (hu : ∀ i,dot3 (N i) (N i)=1) (hmz : ∀ i,0<N i 2) :
    ball center 1 ⊆ convexCore N := by
  intro x hx i
  apply (plane_iff_inner (hmz i) x).2
  have hh := abs_real_inner_le_norm (lift (N i)) (x-center)
  rw [unit_lift (hu i),one_mul] at hh
  have hx' : ‖x-center‖<1 := by simpa [mem_ball,dist_eq_norm] using hx
  linarith [neg_abs_le ⟪lift (N i),x-center⟫]

/-- Every model complement point lies below zero and outside the unit sphere. -/
theorem complement_sphere {I : Type*} (N : I → Raw)
    (hu : ∀ i,dot3 (N i) (N i)=1) (hmz : ∀ i,0<N i 2)
    {x : E} (hx : x∈model N) :
    x 2≤0 ∧ 1≤‖x-center‖ := by
  refine ⟨hx.1,?_⟩
  by_contra! h
  have hb : x∈ball center 1 := by simpa [mem_ball,dist_eq_norm] using h
  exact convexCore_subset N (sphere_ball_core N hu hmz hb) hx

/-- Vertical clearance bound on the actual finite model. -/
theorem vertical_clearance {I : Type*} (N : I → Raw) (hne : (model N).Nonempty)
    (hu : ∀ i,dot3 (N i) (N i)=1) (hmz : ∀ i,0<N i 2)
    (z : ℝ) (hz : 3/5≤z) :
    Real.sqrt ((4/5)^2+z^2) ≤ Metric.infDist (HardySphereNormals.axis z) (model N) := by
  apply (Metric.le_infDist hne).2
  intro x hx
  obtain ⟨hbelow,hout⟩ := complement_sphere N hu hmz hx
  rw [dist_comm,dist_eq_norm]
  exact HardySphereNormals.vertical_distance x z hz hbelow hout

/-- Ball of radius b at the inward normal child anchor, using exact
arrangement protection rather than a local smooth-chart approximation. -/
theorem inward_ball_core {I : Type*} (N : I → Raw)
    (hu : ∀ i,dot3 (N i) (N i)=1) (hmz : ∀ i,0<N i 2)
    {M b : ℝ} (hb : 0<b) (hbM : 2*b≤M)
    {i : I} (Y : Raw) (hY : OnFacet N (some i) Y)
    (hclear : ArrangementClear N M Y) :
    ball (lift Y+b • lift (N i)) b ⊆ convexCore N := by
  intro X hX j
  have hrad : ‖X-(lift Y+b • lift (N i))‖<b := by simpa [mem_ball,dist_eq_norm] using hX
  have hnorm : ‖b • lift (N i)‖=b := by rw [norm_smul,unit_lift (hu i),mul_one,Real.norm_eq_abs,abs_of_pos hb]
  have hdist : ‖X-lift Y‖<2*b := by
    have h := norm_add_le (X-(lift Y+b • lift (N i))) (b • lift (N i))
    have he : X-(lift Y+b • lift (N i))+b • lift (N i)=X-lift Y := by abel
    rw [he,hnorm] at h
    linarith
  have hd : euclideanDist (WithLp.ofLp X) Y≤M := by
    rw [euclideanDist_eq_PiL2,dist_eq_norm]
    change ‖X-lift Y‖≤M
    linarith
  have hact := sloping_facet_stays_active N hY hclear hd
  refine lt_of_le_of_lt (hact.2 j) ?_
  apply (plane_iff_inner (hmz i) X).2
  have hYeq : ⟪lift (N i),lift Y-center⟫= -1 := by
    rw [← dot_inner]
    have hh := hY.1
    unfold eval sphericalPlane at hh
    change Y 2 = -(N i 0)/(N i 2)*Y 0 + -(N i 1)/(N i 2)*Y 1+(3/5-1/(N i 2)) at hh
    field_simp [(hmz i).ne'] at hh
    change N i 0*(Y 0-0)+N i 1*(Y 1-0)+N i 2*(Y 2-3/5)= -1
    nlinarith
  have hinner : |⟪lift (N i),X-(lift Y+b • lift (N i))⟫| < b := by
    have h := abs_real_inner_le_norm (lift (N i)) (X-(lift Y+b • lift (N i)))
    rw [unit_lift (hu i),one_mul] at h
    exact h.trans_lt hrad
  have hlin : X-center=(X-(lift Y+b • lift (N i)))+
      (lift Y-center)+b • lift (N i) := by abel
  rw [hlin,inner_add_right,inner_add_right,real_inner_smul_right,hYeq,real_inner_self_eq_norm_sq,
    unit_lift (hu i)]
  nlinarith [neg_abs_le ⟪lift (N i),X-(lift Y+b • lift (N i))⟫]

/-- Same unit-ball argument with a smaller ball shifted inward by beta. -/
theorem offset_ball_core {I : Type*} (N : I → Raw)
    (hu : ∀ i,dot3 (N i) (N i)=1) (hmz : ∀ i,0<N i 2)
    (i : I) (β : ℝ) (hβ : 0≤β) (_hβ' : β<1) :
    ball (center-β • lift (N i)) (1-β) ⊆ convexCore N := by
  intro X hX
  apply sphere_ball_core N hu hmz
  have hh : ‖X-(center-β • lift (N i))‖<1-β := by simpa [mem_ball,dist_eq_norm] using hX
  have hnorm : ‖β • lift (N i)‖=β := by rw [norm_smul,unit_lift (hu i),mul_one,Real.norm_eq_abs,abs_of_nonneg hβ]
  have h := norm_sub_le (X-(center-β • lift (N i))) (β • lift (N i))
  have he : X-(center-β • lift (N i))-β • lift (N i)=X-center := by abel
  rw [he,hnorm] at h
  rw [mem_ball,dist_eq_norm]
  linarith

theorem support_tangent {I : Type*} (N : I → Raw)
    (hunit : ∀ i,dot3 (N i) (N i)=1) (hmz : ∀ i,0<N i 2)
    (i : I) (Y : Raw) (hY : OnFacet N (some i) Y) :
    ⟪lift (N i),lift Y-center+lift (N i)⟫=0 := by
  rw [inner_add_right,← dot_inner,real_inner_self_eq_norm_sq,unit_lift (hunit i)]
  have hh := hY.1
  unfold eval sphericalPlane at hh
  change Y 2 = -(N i 0)/(N i 2)*Y 0 + -(N i 1)/(N i 2)*Y 1+(3/5-1/(N i 2)) at hh
  field_simp [(hmz i).ne'] at hh
  change N i 0*(Y 0-0)+N i 1*(Y 1-0)+N i 2*(Y 2-3/5)+1^2=0
  nlinarith

theorem orthogonal_distance_sq (m Y : E) (hm : ‖m‖=1)
    (htan : ⟪m,Y-center+m⟫=0) (β b : ℝ) :
    dist (center-β • m) (Y+b • m)^2 =
       (1-β-b)^2+‖Y-center+m‖^2 := by
  let v := Y-center+m
  have heq : Y+b • m-(center-β • m)=v-(1-β-b) • m := by
    dsimp [v]
    rw [sub_smul,sub_smul,one_smul]
    abel
  have hvm : ⟪v,m⟫=0 := by rw [real_inner_comm]; exact htan
  rw [dist_comm,dist_eq_norm,heq,norm_sub_sq_real,real_inner_smul_right,
    hvm,norm_smul,hm,mul_one,Real.norm_eq_abs,sq_abs]
  ring

/-- Actual radial segment cost for each retained spherical-template center. -/
theorem radial_segment_bound {I : Type*} [Finite I] (N : I → Raw)
    (hne : (model N).Nonempty)
    (hu : ∀ i,dot3 (N i) (N i)=1) (hmz : ∀ i,0<N i 2)
    {i : I} (Y : Raw) (hY : OnFacet N (some i) Y)
    (hc : ArrangementClear N (100*(2:ℝ)^12*(2:ℝ)^(-256:ℤ)) Y)
    (htan : ‖lift Y-center+lift (N i)‖≤4*(2:ℝ)^(-22:ℤ))
    (β : ℝ) (hβ : β=0 ∨ β=1/64) :
    let b := (2:ℝ)^(-244:ℤ)
    let X := center-β • lift (N i)
    let Z := lift Y+b • lift (N i)
    segment ℝ X Z⊆(model N)ᶜ ∧
    HardyObstacleDetour.segmentCost (fun x=> Metric.infDist x (model N)) X Z≤
      Real.log ((1-β)/b)+(2:ℝ)^(-31:ℤ) := by
  let b := (2:ℝ)^(-244:ℤ)
  let X := center-β • lift (N i)
  let Z := lift Y+b • lift (N i)
  have hb : 0<b := by positivity
  have hβ0 : 0≤β := by rcases hβ with h|h <;> norm_num [h]
  have hβ' : β≤1/64 := by rcases hβ with h|h <;> norm_num [h]
  have hab : b<1-β := by dsimp [b]; norm_num; linarith
  have hball1 : ball X (1-β)⊆convexCore N := offset_ball_core N hu hmz i β hβ0 (by linarith)
  have hball2 : ball Z b⊆convexCore N :=
    inward_ball_core N hu hmz hb (by norm_num [b]) Y hY hc
  obtain ⟨hseg,hcost⟩ := HardySegmentTravel.convex_ball_segment_cost hne (model_closed N)
    (convexCore_convex N hmz) (convexCore_subset N) hb hab hball1 hball2
  have hdsq := orthogonal_distance_sq (lift (N i)) (lift Y) (unit_lift (hu i))
    (support_tangent N hu hmz i Y hY) β b
  have hd : dist X Z=Real.sqrt ((1-β-b)^2+‖lift Y-center+lift (N i)‖^2) := by
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact hdsq
  have hinfl := HardySegmentTravel.facet_inflation b β ‖lift Y-center+lift (N i)‖ rfl hβ
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using htan)
  refine ⟨hseg,hcost.trans ?_⟩
  rw [hd]
  have he : Real.sqrt ((1-β-b)^2+‖lift Y-center+lift (N i)‖^2) *
        (Real.log ((1-β)/b)/(1-β-b)) =
      (Real.sqrt ((1-β-b)^2+‖lift Y-center+lift (N i)‖^2)/(1-β-b))*
        Real.log ((1-β)/b) := by ring
  rw [he]
  linarith

/-- Axis embedding and affine segment parametrization. -/
theorem axis_line (a b t : ℝ) :
    AffineMap.lineMap (HardySphereNormals.axis a) (HardySphereNormals.axis b) t =
      HardySphereNormals.axis (a+(b-a)*t) := by
  rw [AffineMap.lineMap_apply_module]
  ext i
  fin_cases i <;> simp [HardySphereNormals.axis]; ring

theorem axis_dist (a b : ℝ) :
    dist (HardySphereNormals.axis a) (HardySphereNormals.axis b)=|a-b| := by
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,sq_abs]
  simp [HardySphereNormals.axis]

/-- Symmetry of an actual quasihyperbolic segment integral. -/
theorem segment_cost_comm (d : E → ℝ) (x y : E) :
    HardyObstacleDetour.segmentCost d x y=HardyObstacleDetour.segmentCost d y x := by
  unfold HardyObstacleDetour.segmentCost HardyObstacleDetour.segmentDensity
  have he (t:ℝ) : AffineMap.lineMap y x t=AffineMap.lineMap x y (1-t) := by
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,sub_sub_cancel,add_comm]
  simp_rw [he,dist_comm y x]
  have h := intervalIntegral.integral_comp_sub_left (f:=fun t : ℝ=>dist x y/d (AffineMap.lineMap x y t)) (a:=0) (b:=1) 1
  simpa using h.symm

/-- Exact bound for any vertical portion of the modeled approach, expressed
as the actual Euclidean segment cost. -/
theorem vertical_segment_cost {I : Type*} [Finite I] (N : I → Raw)
    (hne : (model N).Nonempty) (hu : ∀ i,dot3 (N i) (N i)=1)
    (hmz : ∀ i,0<N i 2) (l h : ℝ) (hl : 3/5≤l) (hlh : l<h) :
    segment ℝ (HardySphereNormals.axis l) (HardySphereNormals.axis h)⊆(model N)ᶜ ∧
    HardyObstacleDetour.segmentCost (fun x=>Metric.infDist x (model N))
      (HardySphereNormals.axis l) (HardySphereNormals.axis h)≤
      ∫ z in l..h, (Real.sqrt ((4/5)^2+z^2))⁻¹ := by
  let d := fun x : E => Metric.infDist x (model N)
  have hc (z : ℝ) (hz : 3/5≤z) : Real.sqrt ((4/5)^2+z^2)≤d (HardySphereNormals.axis z) :=
    vertical_clearance N hne hu hmz z hz
  have hzpos (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      3/5≤l+(h-l)*t := by nlinarith [mul_nonneg (by linarith : 0≤h-l) ht.1]
  have hseg : segment ℝ (HardySphereNormals.axis l) (HardySphereNormals.axis h)⊆(model N)ᶜ := by
    rw [segment_eq_image_lineMap]
    intro x hx
    obtain ⟨t,ht,rfl⟩ := hx
    rw [axis_line]
    apply (model_closed N).notMem_iff_infDist_pos hne |>.mpr
    exact (Real.sqrt_pos.2 (by positivity)).trans_le (hc _ (hzpos t ht))
  have hi := HardyObstacleDetour.segmentDensity_integrable
    ((Metric.lipschitz_infDist_pt (model N)).continuous.continuousOn : ContinuousOn d (model N)ᶜ)
    (fun z hz => (model_closed N).notMem_iff_infDist_pos hne |>.mp hz) hseg
  let f := fun z : ℝ=> (Real.sqrt ((4/5)^2+z^2))⁻¹
  have hfcont : Continuous f := by
    apply Continuous.inv₀ (by fun_prop)
    intro z; exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hg : Continuous (fun t : ℝ => (h-l)*f (l+(h-l)*t)) := by fun_prop
  refine ⟨hseg,?_⟩
  unfold HardyObstacleDetour.segmentCost
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (h-l)*f (l+(h-l)*t) := by
      apply intervalIntegral.integral_mono_on zero_le_one hi (hg.intervalIntegrable _ _)
      intro t ht
      unfold HardyObstacleDetour.segmentDensity
      rw [axis_dist,abs_of_neg (sub_neg.mpr hlh),axis_line,div_eq_mul_inv]
      have hclear := hc _ (hzpos t ht)
      have hh := inv_anti₀ (Real.sqrt_pos.2 (by positivity :
         0<(4/5:ℝ)^2+(l+(h-l)*t)^2)) hclear
      exact (by
        dsimp [f]
        simpa [neg_sub] using mul_le_mul_of_nonneg_left hh (show 0≤h-l by linarith))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul _ (sub_ne_zero.mpr hlh.ne') l]
      simp only [mul_zero,add_zero,mul_one,smul_eq_mul]
      rw [show l+(h-l)=h by ring,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hlh.ne'),one_mul]

/-- The good-facet shortcut is an actual segment, with the exact upper bound. -/
theorem chord_segment_bound {I : Type*} [Finite I] (N : I → Raw)
    (hne : (model N).Nonempty) (hu : ∀ i,dot3 (N i) (N i)=1)
    (hmz : ∀ i,0<N i 2) (i : I) (hq : N i 2≤4/5)
    (a : ℝ) (ha : 0≤a) (ha' : a<1) :
    let X := HardySphereNormals.axis (3/5+a)
    let Y := center-a • lift (N i)
    segment ℝ X Y⊆(model N)ᶜ ∧
    HardyObstacleDetour.segmentCost (fun x=>Metric.infDist x (model N)) X Y≤
      (19/10)*a/(1-a) := by
  let X := HardySphereNormals.axis (3/5+a)
  let Y := center-a • lift (N i)
  have heX : X=center+a • HardySphereNormals.axis 1 := by
    ext k
    fin_cases k <;> simp [X,center,HardySphereNormals.axis]
  have heY : Y=center+a • (-lift (N i)) := by dsimp [Y]; simp; abel
  have hn : ‖HardySphereNormals.axis 1‖=1 := by
    have hzero : HardySphereNormals.axis 0=0 := by ext k; fin_cases k <;> simp [HardySphereNormals.axis]
    have hh := axis_dist 1 0
    rw [hzero,dist_zero_right] at hh
    norm_num at hh
    exact hh
  have hm : ‖-lift (N i)‖=1 := by rw [norm_neg,unit_lift (hu i)]
  have hline (t : ℝ) : AffineMap.lineMap X Y t =
      center+((1-t)*a) • HardySphereNormals.axis 1+(t*a) • (-lift (N i)) := by
    rw [heX,heY,AffineMap.lineMap_apply_module,smul_add,smul_add,smul_smul,smul_smul]
    have hc : (1-t) • center+t • center=center := by rw [← add_smul]; simp
    rw [show (1-t) • center+((1-t)*a) • HardySphereNormals.axis 1+
        (t • center+(t*a) • (-lift (N i))) =
        ((1-t) • center+t • center)+((1-t)*a) • HardySphereNormals.axis 1+
        (t*a) • (-lift (N i)) by abel,hc]
  have hclear : ∀ z∈segment ℝ X Y, 1-a≤Metric.infDist z (model N) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := (show z∈(AffineMap.lineMap X Y) '' Icc (0:ℝ) 1 from
      by rwa [segment_eq_image_lineMap] at hz)
    rw [hline]
    apply (Metric.le_infDist hne).2
    intro v hv
    have hh := HardySphereNormals.chord_clearance center v (HardySphereNormals.axis 1)
      (-lift (N i)) a t ha ht.1 ht.2 hn hm (complement_sphere N hu hmz hv).2
    rw [dist_comm,dist_eq_norm]
    exact hh
  have hseg : segment ℝ X Y⊆(model N)ᶜ := by
    intro z hz
    apply (model_closed N).notMem_iff_infDist_pos hne |>.mpr
    exact (sub_pos.mpr ha').trans_le (hclear z hz)
  have hdist : dist X Y≤(19/10)*a := by
    rw [dist_eq_norm,heX,heY,show center+a • HardySphereNormals.axis 1-(center+a • (-lift (N i))) =
        a • HardySphereNormals.axis 1-a • (-lift (N i)) by abel]
    have he : a • HardySphereNormals.axis 1=HardySphereNormals.axis a := by
      ext k; fin_cases k <;> simp [HardySphereNormals.axis]
    rw [he]
    exact HardySphereNormals.good_chord_length (-lift (N i)) a hm (by change -(4/5)≤ -N i 2; linarith) ha
  refine ⟨hseg,?_⟩
  apply (HardyObstacleDetour.segmentCost_le_of_clearance
    ((Metric.lipschitz_infDist_pt (model N)).continuous.continuousOn)
    (fun z hz => (model_closed N).notMem_iff_infDist_pos hne |>.mp hz) hseg
    (sub_pos.mpr ha') hclear).trans
  exact div_le_div_of_nonneg_right hdist (by linarith)

/-- The vertical part removed by the shortcut has at least log(1+a) cost
in the explicit vertical upper comparison. -/
theorem omitted_vertical (a : ℝ) (ha : 0≤a) :
    Real.log (1+a) ≤ ∫ z in (3/5:ℝ)..(3/5+a), (Real.sqrt ((4/5)^2+z^2))⁻¹ := by
  rw [HardySphereTravel.vertical_exact _ (by linarith)]
  apply Real.log_le_log (by positivity)
  have hs : (1+(3/5)*a:ℝ)≤Real.sqrt ((4/5)^2+(3/5+a)^2) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg a]
  apply (le_div_iff₀ (by norm_num)).2
  linarith

def upperHalf : Set E := {x | 0<x 2}

theorem upperHalf_convex : Convex ℝ upperHalf := by
  intro x hx y hy a b ha hb hab
  change 0<x 2 at hx
  change 0<y 2 at hy
  change 0<a*x 2+b*y 2
  rcases eq_or_lt_of_le ha with h|h
  · rw [← h,zero_add] at hab
    rw [← h,zero_mul,zero_add,hab,one_mul]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

theorem upperHalf_subset {I : Type*} (N : I → Raw) : upperHalf⊆(model N)ᶜ := by
  intro x hx hf
  exact (not_le_of_gt hx) hf.1

theorem upper_ball (x : E) (_h : 0<x 2) : ball x (x 2)⊆upperHalf := by
  intro y hy
  have hh : ‖y-x‖<x 2 := by simpa [mem_ball,dist_eq_norm] using hy
  have hh' : |y 2-x 2|≤‖y-x‖ := by
    exact PiLp.norm_apply_le (y-x) 2
  change 0<y 2
  linarith [neg_abs_le (y 2-x 2)]

theorem horizontal_orthogonal_dist (Y : E) (hy : Y 2=0) (a b : ℝ) :
    dist (HardySphereNormals.axis a) (Y+HardySphereNormals.axis b)^2 =
       ‖Y‖^2+(a-b)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (0-(Y 0+0))^2+(0-(Y 1+0))^2+(a-(Y 2+b))^2=
    (Y 0)^2+(Y 1)^2+(Y 2)^2+(a-b)^2
  rw [hy]
  ring

theorem flat_segment_inflation (v H : ℝ) (hv : 0≤v) (hv' : v≤2) (hH : H=2^12) :
    (Real.sqrt (v+(H/2)^2)/(H/2)-1)*Real.log 2≤(2:ℝ)^(-20:ℤ) := by
  subst H
  have hsq : Real.sqrt (v+(2^12/2:ℝ)^2)≤(2^12/2:ℝ)+v/(2^12:ℝ) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity,?_⟩
    norm_num
    nlinarith [sq_nonneg v]
  have hi : Real.sqrt (v+(2^12/2:ℝ)^2)/(2^12/2)-1≤(2:ℝ)/(2^12)^2*v := by
    have hh := div_le_div_of_nonneg_right hsq (by norm_num : 0≤(2^12/2:ℝ))
    norm_num at hh ⊢
    linarith
  calc
    _ ≤ ((2:ℝ)/(2^12)^2*v)*1 := mul_le_mul hi
      (by linarith [Real.log_le_sub_one_of_pos (x:=2) (by norm_num)])
      (Real.log_nonneg (by norm_num)) (by positivity)
    _ ≤ _ := by norm_num; linarith

/-- Actual two-segment top-plane path and its exact effective length bound. -/
theorem flat_path_bound {I : Type*} [Finite I] (N : I → Raw)
    (hne : (model N).Nonempty) (Y : E) (hy : Y 2=0) (hv : ‖Y‖^2≤2) :
    let H := (2:ℝ)^12
    let b := (2:ℝ)^(-244:ℤ)
    let X := HardySphereNormals.axis H
    let W := Y+HardySphereNormals.axis (H/2)
    let Z := Y+HardySphereNormals.axis b
    segment ℝ X W⊆(model N)ᶜ ∧ segment ℝ W Z⊆(model N)ᶜ ∧
    HardyObstacleDetour.segmentCost (fun x=>Metric.infDist x (model N)) X W+
      HardyObstacleDetour.segmentCost (fun x=>Metric.infDist x (model N)) W Z ≤
      Real.log (1/(2:ℝ)^(-256:ℤ))+(2:ℝ)^(-20:ℤ) := by
  let H := (2:ℝ)^12
  let b := (2:ℝ)^(-244:ℤ)
  let X := HardySphereNormals.axis H
  let W := Y+HardySphereNormals.axis (H/2)
  let Z := Y+HardySphereNormals.axis b
  have hH : 0<H := by positivity
  have hb : 0<b := by positivity
  have hX : X 2=H := rfl
  have hW : W 2=H/2 := by change Y 2+H/2=H/2; rw [hy,zero_add]
  have hZ : Z 2=b := by change Y 2+b=b; rw [hy,zero_add]
  have hball1 : ball X H⊆upperHalf := by rw [← hX]; exact upper_ball _ (by rw [hX]; positivity)
  have hball2 : ball W (H/2)⊆upperHalf := by rw [← hW]; exact upper_ball _ (by rw [hW]; positivity)
  have hball3 : ball Z b⊆upperHalf := by rw [← hZ]; exact upper_ball _ (by rw [hZ]; positivity)
  obtain ⟨hs1,hc1⟩ := HardySegmentTravel.convex_ball_segment_cost hne (model_closed N) upperHalf_convex
    (upperHalf_subset N) (show 0<H/2 by positivity) (show H/2<H by linarith) hball1 hball2
  obtain ⟨hs2,hc2⟩ := HardySegmentTravel.convex_ball_segment_cost hne (model_closed N) upperHalf_convex
    (upperHalf_subset N) hb (show b<H/2 by norm_num [b,H]) hball2 hball3
  have hd1 : dist X W=Real.sqrt (‖Y‖^2+(H/2)^2) := by
    have h := horizontal_orthogonal_dist Y hy H (H/2)
    change dist X W ^2=‖Y‖^2+(H-H/2)^2 at h
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    rw [show H-H/2=H/2 by ring] at h
    exact h
  have hd2 : dist W Z=H/2-b := by
    rw [dist_eq_norm,show W-Z=HardySphereNormals.axis (H/2)-HardySphereNormals.axis b by dsimp [W,Z]; abel,
      ← dist_eq_norm,axis_dist,abs_of_pos (by norm_num [H,b])]
  rw [hd1,show H/(H/2)=2 by field_simp,show H-H/2=H/2 by ring] at hc1
  rw [hd2,← mul_div_assoc,mul_comm (H/2-b),mul_div_cancel_right₀ _ (by norm_num [H,b])] at hc2
  have h1 := flat_segment_inflation (‖Y‖^2) H (sq_nonneg _) hv rfl
  have hc1' : HardyObstacleDetour.segmentCost (fun x=>Metric.infDist x (model N)) X W≤
      Real.log 2+(2:ℝ)^(-20:ℤ) := by
    have he : Real.sqrt (‖Y‖^2+(H/2)^2)*(Real.log 2/(H/2)) =
       (Real.sqrt (‖Y‖^2+(H/2)^2)/(H/2))*Real.log 2 := by ring
    rw [he] at hc1
    rw [sub_mul,one_mul] at h1
    exact hc1.trans (by linarith)
  have hlog : Real.log 2+Real.log ((H/2)/b)=Real.log (1/(2:ℝ)^(-256:ℤ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    norm_num [H,b]
  refine ⟨hs1,hs2,?_⟩
  change HardyObstacleDetour.segmentCost (fun x=>Metric.infDist x (model N)) X W+
    HardyObstacleDetour.segmentCost (fun x=>Metric.infDist x (model N)) W Z ≤ _
  linarith

end
end HardyTemplateTravel

#print axioms HardyTemplateTravel.dot_inner
#print axioms HardyTemplateTravel.unit_lift
#print axioms HardyTemplateTravel.plane_iff_inner
#print axioms HardyTemplateTravel.model_closed
#print axioms HardyTemplateTravel.model_nonempty
#print axioms HardyTemplateTravel.convexCore_convex
#print axioms HardyTemplateTravel.convexCore_subset
#print axioms HardyTemplateTravel.sphere_ball_core
#print axioms HardyTemplateTravel.complement_sphere
#print axioms HardyTemplateTravel.vertical_clearance
#print axioms HardyTemplateTravel.inward_ball_core

#print axioms HardyTemplateTravel.offset_ball_core
#print axioms HardyTemplateTravel.support_tangent
#print axioms HardyTemplateTravel.orthogonal_distance_sq
#print axioms HardyTemplateTravel.radial_segment_bound

#print axioms HardyTemplateTravel.axis_line
#print axioms HardyTemplateTravel.axis_dist
#print axioms HardyTemplateTravel.segment_cost_comm
#print axioms HardyTemplateTravel.vertical_segment_cost

#print axioms HardyTemplateTravel.chord_segment_bound
#print axioms HardyTemplateTravel.omitted_vertical

#print axioms HardyTemplateTravel.upperHalf_convex
#print axioms HardyTemplateTravel.upperHalf_subset
#print axioms HardyTemplateTravel.upper_ball
#print axioms HardyTemplateTravel.horizontal_orthogonal_dist
#print axioms HardyTemplateTravel.flat_segment_inflation
#print axioms HardyTemplateTravel.flat_path_bound

end AvkhadievHardyProblem8
