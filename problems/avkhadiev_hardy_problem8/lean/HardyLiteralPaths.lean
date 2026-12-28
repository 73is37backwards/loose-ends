module
public import problems.avkhadiev_hardy_problem8.lean.HardyTemplateTravel
public import problems.avkhadiev_hardy_problem8.lean.HardyBranchingCertificate
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorGeometry
public import problems.avkhadiev_hardy_problem8.lean.HardySphereCertificate
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set Metric MeasureTheory
open HardyTemplateTravel HardyRetainedPrisms HardyIFSAttractor HardyObstacleDetour
namespace HardyLiteralPaths
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

abbrev I := NormalIndices
local instance : Finite I := normalIndices_finite
abbrev J := RetainedSites inwardNormal
abbrev E := HardyTemplateTravel.E
abbrev F := HardyTemplateTravel.model inwardNormal
def H : ℝ := 2^12
def b : ℝ := (2:ℝ)^(-244:ℤ)
def lambda0 : ℝ := (2:ℝ)^(-256:ℤ)
def A : ℝ := 1/64
abbrev d (x : E) := Metric.infDist x F
abbrev region : Set E := Fᶜ ∩ closedBall 0 (H+2)

theorem model_ne : F.Nonempty := model_nonempty inwardNormal normalIndexZero inwardNormal_zero

theorem axis_norm (z : ℝ) : ‖HardySphereNormals.axis z‖=|z| := by
  have hzero : HardySphereNormals.axis 0=0 := by ext k; fin_cases k <;> simp [HardySphereNormals.axis]
  simpa [hzero] using axis_dist z 0

theorem edge_cost {x y : E} (hs : segment ℝ x y⊆Fᶜ)
    (hx : ‖x‖≤H+2) (hy : ‖y‖≤H+2) :
    PolyCost region d x y (segmentCost d x y) := by
  have hball : segment ℝ x y⊆closedBall (0:E) (H+2) :=
    (convex_closedBall _ _).segment_subset (by simpa [mem_closedBall,dist_zero_right] using hx)
      (by simpa [mem_closedBall,dist_zero_right] using hy)
  have hsub : segment ℝ x y⊆region := subset_inter hs hball
  exact PolyCost.edge hsub (segmentDensity_integrable (S:=region) (d:=d)
    ((Metric.lipschitz_infDist_pt F).continuous.continuousOn)
    (fun z hz => (model_closed inwardNormal).notMem_iff_infDist_pos model_ne |>.mp hz.1) hsub)

theorem center_norm : ‖HardyTemplateTravel.center‖=3/5 := by
  unfold HardyTemplateTravel.center
  rw [axis_norm,abs_of_pos (by norm_num)]

theorem norm_center_site (j : J) : ‖HardyTemplateTravel.lift (HardyAnchorGeometry.Y j)‖≤2 := by
  have h := root_euclidean_radius _ (retained_center_root inwardNormal normalIndexZero inwardNormal_zero j.property)
  rw [euclideanDist_eq_PiL2] at h
  change dist (HardyTemplateTravel.lift (HardyAnchorGeometry.Y j)) (HardyTemplateTravel.lift 0)≤2 at h
  rw [show HardyTemplateTravel.lift 0=(0:E) by rfl,dist_zero_right] at h
  exact h

theorem site_tangent (i : I) (k : Fin 2 → ℤ) (hj : retained inwardNormal (some i) k) :
    ‖HardyTemplateTravel.lift (latticeSite inwardNormal (some i) k)-HardyTemplateTravel.center+
     HardyTemplateTravel.lift (inwardNormal i)‖≤4*(2:ℝ)^(-22:ℤ) := by
  have h : euclideanDist (latticeSite inwardNormal (some i) k) (facetOrigin inwardNormal (some i))≤4*(2:ℝ)^(-22:ℤ) := hj.2.2
  rw [euclideanDist_eq_PiL2,dist_eq_norm] at h
  have he : HardyTemplateTravel.lift (latticeSite inwardNormal (some i) k)-
    HardyTemplateTravel.center+HardyTemplateTravel.lift (inwardNormal i) =
    WithLp.toLp 2 (latticeSite inwardNormal (some i) k)-
    WithLp.toLp 2 (facetOrigin inwardNormal (some i)) := by
    change HardyTemplateTravel.lift (latticeSite inwardNormal (some i) k)-
      HardyTemplateTravel.center+HardyTemplateTravel.lift (inwardNormal i)=
      HardyTemplateTravel.lift (latticeSite inwardNormal (some i) k)-
      HardyTemplateTravel.lift (sphereCenter-inwardNormal i)
    have hEq : HardyTemplateTravel.lift (sphereCenter-inwardNormal i)=
        HardyTemplateTravel.center-HardyTemplateTravel.lift (inwardNormal i) := by rfl
    rw [hEq]
    abel
  rw [he]
  exact h

theorem endpoint_expr (j : J) :
    HardyTemplateTravel.lift (HardyAnchorGeometry.S j HardyAnchorGeometry.o) =
      HardyTemplateTravel.lift (HardyAnchorGeometry.Y j)+b • HardyTemplateTravel.lift (HardyAnchorGeometry.m j) := by
  unfold HardyAnchorGeometry.S
  rw [templateAffine_apply]
  have ho : HardyAnchorGeometry.o=H • e3 := by ext k; fin_cases k <;> simp [HardyAnchorGeometry.o,H,HardyAnchorGeometry.H,e3]
  rw [ho]
  have he := (frameLinear (HardyAnchorGeometry.m j+e3)).map_smul H e3
  change frame (HardyAnchorGeometry.m j+e3) (H • e3)=H • frame (HardyAnchorGeometry.m j+e3) e3 at he
  rw [he,frame_e3 (HardyAnchorGeometry.m_unit j) (HardyAnchorGeometry.m_pos j),smul_smul]
  have hh : HardyAnchorGeometry.a*H=b := by norm_num [HardyAnchorGeometry.a,H,b]
  rw [hh]
  rfl

theorem log_base : Real.log H+Real.log (1/b)=Real.log (1/lambda0) := by
  rw [← Real.log_mul (by norm_num [H]) (by norm_num [b])]
  congr 1
  norm_num [H,b,lambda0]

theorem cost_error : H⁻¹^2+(2:ℝ)^(-31:ℤ)≤(2:ℝ)^(-20:ℤ) := by norm_num [H]

theorem radial_path_norms {i : I} {Y : E} (hy : ‖Y‖≤2) (β : ℝ) (hβ : 0≤β) (hβ' : β≤1) :
    ‖HardyTemplateTravel.center-β • HardyTemplateTravel.lift (inwardNormal i)‖≤H+2 ∧
    ‖Y+b • HardyTemplateTravel.lift (inwardNormal i)‖≤H+2 := by
  have hm := unit_lift (inwardNormal_unit i)
  constructor
  · have hh := norm_sub_le HardyTemplateTravel.center (β • HardyTemplateTravel.lift (inwardNormal i))
    rw [norm_smul,hm,Real.norm_eq_abs,abs_of_nonneg hβ,mul_one,center_norm] at hh
    norm_num [H]
    linarith
  · have hh := norm_add_le Y (b • HardyTemplateTravel.lift (inwardNormal i))
    rw [norm_smul,hm,Real.norm_eq_abs,abs_of_pos (by norm_num [b] : 0<b),mul_one] at hh
    have hb : b≤1 := by norm_num [b]
    norm_num [H]
    linarith

theorem slope_route (i : I) (k : Fin 2 → ℤ) (hj : retained inwardNormal (some i) k)
    (hy : ‖HardyTemplateTravel.lift (latticeSite inwardNormal (some i) k)‖≤2) :
    let Y := latticeSite inwardNormal (some i) k
    let Z := HardyTemplateTravel.lift Y+b • HardyTemplateTravel.lift (inwardNormal i)
    ∃ C : ℝ, PolyCost region d (HardySphereNormals.axis H) Z C ∧
      C≤HardyBranchingCertificate.labelCost (some i) := by
  let Y := latticeSite inwardNormal (some i) k
  let Z := HardyTemplateTravel.lift Y+b • HardyTemplateTravel.lift (inwardNormal i)
  have htan := site_tangent i k hj
  have hs : ArrangementClear inwardNormal (100*(2:ℝ)^12*(2:ℝ)^(-256:ℤ)) Y := hj.2.1
  have hH : (3/5:ℝ)<H := by norm_num [H]
  have hnH : ‖HardySphereNormals.axis H‖≤H+2 := by rw [axis_norm,abs_of_pos (by positivity)]; linarith
  have hnormC : ‖HardyTemplateTravel.center‖≤H+2 := by rw [center_norm]; norm_num [H]
  obtain ⟨_,hnormZ⟩ := radial_path_norms (i:=i) hy 0 (by norm_num) (by norm_num)
  by_cases hgood : inwardNormal i 2≤4/5
  · let Q := HardySphereNormals.axis (3/5+A)
    let R := HardyTemplateTravel.center-A • HardyTemplateTravel.lift (inwardNormal i)
    have hA0 : 0≤A := by norm_num [A]
    have hA1 : A<1 := by norm_num [A]
    have hQnorm : ‖Q‖≤H+2 := by unfold Q; rw [axis_norm]; norm_num [A,H]
    obtain ⟨hRnorm,_⟩ := radial_path_norms (i:=i) hy A hA0 hA1.le
    obtain ⟨hv,hvc⟩ := vertical_segment_cost inwardNormal model_ne inwardNormal_unit inwardNormal_pos
       (3/5+A) H (by linarith) (by norm_num [H,A])
    have hv' : segment ℝ (HardySphereNormals.axis H) Q⊆Fᶜ := by rwa [segment_symm]
    have hvc' : segmentCost d (HardySphereNormals.axis H) Q ≤
        ∫ z in (3/5+A)..H, (Real.sqrt ((4/5)^2+z^2))⁻¹ := by rw [segment_cost_comm]; exact hvc
    obtain ⟨hch,hchc⟩ := chord_segment_bound inwardNormal model_ne inwardNormal_unit inwardNormal_pos i hgood A hA0 hA1
    obtain ⟨hr,hrc⟩ := radial_segment_bound inwardNormal model_ne inwardNormal_unit inwardNormal_pos Y hj.1 hs htan A (Or.inr rfl)
    have hcomp (z : ℝ) : 0 < (4/5:ℝ)^2+z^2 := by positivity
    have hcont : Continuous (fun z : ℝ=> (Real.sqrt ((4/5)^2+z^2))⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun z=> (Real.sqrt_pos.2 (hcomp z)).ne')
    have hadd := intervalIntegral.integral_add_adjacent_intervals
       (hcont.intervalIntegrable (μ:=volume) (3/5) (3/5+A)) (hcont.intervalIntegrable (μ:=volume) (3/5+A) H)
    have hupper := HardySphereTravel.vertical_upper H (by norm_num [H])
    have hremove := omitted_vertical A hA0
    have hsaving := HardySphereCertificate.corner_saving
    change (2:ℝ)^(-10:ℤ)<Real.log ((1+A)/(1-A))-(19/10)*A/(1-A) at hsaving
    rw [Real.log_div (by positivity) (by linarith)] at hsaving
    have hlograd : Real.log ((1-A)/b)=Real.log (1-A)+Real.log (1/b) := by
      rw [show (1-A)/b=(1-A)*(1/b) by ring,Real.log_mul (by linarith) (by norm_num [b])]
    refine ⟨segmentCost d (HardySphereNormals.axis H) Q+segmentCost d Q R+segmentCost d R Z,
        (edge_cost hv' hnH hQnorm).trans (edge_cost hch hQnorm hRnorm) |>.trans (edge_cost hr hRnorm hnormZ),?_⟩
    change segmentCost d Q R≤(19/10)*A/(1-A) at hchc
    change segmentCost d R Z≤Real.log ((1-A)/b)+(2:ℝ)^(-31:ℤ) at hrc
    rw [hlograd] at hrc
    simp only [HardyBranchingCertificate.labelCost,ite_eq_left hgood]
    change _≤Real.log (1/lambda0)+Real.log (5/4)+(2:ℝ)^(-20:ℤ)-(2:ℝ)^(-10:ℤ)
    linarith [log_base,cost_error]
  · obtain ⟨hv,hvc⟩ := vertical_segment_cost inwardNormal model_ne inwardNormal_unit inwardNormal_pos
      (3/5) H le_rfl hH
    have hv' : segment ℝ (HardySphereNormals.axis H) HardyTemplateTravel.center⊆Fᶜ := by rw [segment_symm]; exact hv
    have hvc' : segmentCost d (HardySphereNormals.axis H) HardyTemplateTravel.center ≤
       ∫ z in (3/5:ℝ)..H, (Real.sqrt ((4/5)^2+z^2))⁻¹ := by rw [segment_cost_comm]; exact hvc
    obtain ⟨hr,hrc⟩ := radial_segment_bound inwardNormal model_ne inwardNormal_unit inwardNormal_pos Y hj.1 hs htan 0 (Or.inl rfl)
    simp only [zero_smul,sub_zero] at hr hrc
    have hupper := HardySphereTravel.vertical_upper H (by norm_num [H])
    refine ⟨segmentCost d (HardySphereNormals.axis H) HardyTemplateTravel.center+segmentCost d HardyTemplateTravel.center Z,
       (edge_cost hv' hnH hnormC).trans (edge_cost hr hnormC hnormZ),?_⟩
    change segmentCost d HardyTemplateTravel.center Z≤Real.log (1/b)+(2:ℝ)^(-31:ℤ) at hrc
    simp only [HardyBranchingCertificate.labelCost,ite_eq_right hgood,sub_zero]
    change _≤Real.log (1/lambda0)+Real.log (5/4)+(2:ℝ)^(-20:ℤ)
    linarith [log_base,cost_error]

/-- Literal retained site yields an actual model path at the exact siteCost,
confined to the ball where ancestor clearance comparison is valid. -/
theorem literal_model_path (j : J) :
    ∃ C : ℝ, PolyCost region d (HardyTemplateTravel.lift HardyAnchorGeometry.o)
       (HardyTemplateTravel.lift (HardyAnchorGeometry.S j HardyAnchorGeometry.o)) C ∧
       C≤HardyBranchingCertificate.siteCost j := by
  rw [endpoint_expr]
  change ∃ C : ℝ, PolyCost region d (HardySphereNormals.axis H)
       (HardyTemplateTravel.lift (HardyAnchorGeometry.Y j)+b • HardyTemplateTravel.lift (HardyAnchorGeometry.m j)) C ∧ _
  obtain ⟨⟨label,k⟩,hj⟩ := j
  have hn := norm_center_site (⟨(label,k),hj⟩:J)
  cases label with
  | some i =>
    exact slope_route i k hj hn
  | none =>
    let Y := HardyTemplateTravel.lift (latticeSite inwardNormal none k)
    have hy : Y 2=0 := hj.1.1
    have hroot := retained_center_root inwardNormal normalIndexZero inwardNormal_zero hj
    obtain ⟨h0,h1,_,_⟩ := root_coordinates _ hroot
    have hv : ‖Y‖^2≤2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,hy]
      change (latticeSite inwardNormal none k 0)^2+(latticeSite inwardNormal none k 1)^2+0^2≤2
      have hh0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hh1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hh0 hh1
      nlinarith
    let X := HardySphereNormals.axis H
    let W := Y+HardySphereNormals.axis (H/2)
    let Z := Y+HardySphereNormals.axis b
    obtain ⟨hs1,hs2,hcost⟩ := flat_path_bound inwardNormal model_ne Y hy hv
    have hXnorm : ‖X‖≤H+2 := by unfold X; rw [axis_norm,abs_of_pos (by norm_num [H])]; linarith
    have hWnorm : ‖W‖≤H+2 := by
      have hh := norm_add_le Y (HardySphereNormals.axis (H/2))
      rw [axis_norm,abs_of_pos (by norm_num [H])] at hh
      change ‖Y‖≤2 at hn
      dsimp [W]
      norm_num [H] at hh ⊢
      linarith
    have hZnorm : ‖Z‖≤H+2 := by
      have hh := norm_add_le Y (HardySphereNormals.axis b)
      rw [axis_norm,abs_of_pos (by norm_num [b])] at hh
      dsimp [Z]
      change ‖Y‖≤2 at hn
      have hb : b≤1 := by norm_num [b]
      norm_num [H]
      linarith
    have hZeq : Z=HardyTemplateTravel.lift (HardyAnchorGeometry.Y (⟨(none,k),hj⟩:J))+
      b • HardyTemplateTravel.lift (HardyAnchorGeometry.m (⟨(none,k),hj⟩:J)) := by
      change Y+HardySphereNormals.axis b=Y+b • HardyTemplateTravel.lift e3
      congr 1
      ext t
      fin_cases t <;> simp [HardySphereNormals.axis,HardyTemplateTravel.lift,e3]
    refine ⟨segmentCost d X W+segmentCost d W Z,?_,hcost⟩
    rw [← hZeq]
    exact (edge_cost hs1 hXnorm hWnorm).trans (edge_cost hs2 hWnorm hZnorm)

end
end HardyLiteralPaths
#print axioms HardyLiteralPaths.model_ne
#print axioms HardyLiteralPaths.axis_norm
#print axioms HardyLiteralPaths.edge_cost
#print axioms HardyLiteralPaths.center_norm
#print axioms HardyLiteralPaths.norm_center_site
#print axioms HardyLiteralPaths.site_tangent
#print axioms HardyLiteralPaths.endpoint_expr
#print axioms HardyLiteralPaths.log_base
#print axioms HardyLiteralPaths.cost_error
#print axioms HardyLiteralPaths.radial_path_norms
#print axioms HardyLiteralPaths.slope_route

#print axioms HardyLiteralPaths.literal_model_path

end AvkhadievHardyProblem8
