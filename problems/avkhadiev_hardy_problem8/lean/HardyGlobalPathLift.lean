module
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetGeometry
public import problems.avkhadiev_hardy_problem8.lean.HardyTemplateTravel
public import problems.avkhadiev_hardy_problem8.lean.HardyBranchingCertificate

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric MeasureTheory intervalIntegral
open HardyObstacleDetour HardyPeriodicAttractor HardyIFSAttractor HardyRetainedPrisms HardyAnchorGeometry
namespace HardyGlobalPathLift
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

def localF : Set E := HardyAnchorGeometry.lift model
def globalF : Set E := HardyAnchorGeometry.lift C

def localD (x : E) : ℝ := infDist x localF
def globalD (x : E) : ℝ := infDist x globalF

def localRegion : Set E := localFᶜ ∩ closedBall 0 (H+2)

def liftG (z : Z) (w : List J) (x : E) : E :=
  WithLp.toLp 2 (G z w (WithLp.ofLp x))

def affineLiftG (z : Z) (w : List J) : E →ᵃ[ℝ] E :=
  ((WithLp.linearEquiv 2 ℝ V).symm.toLinearMap.toAffineMap).comp
    ((G z w).toAffineEquiv.toAffineMap.comp ((WithLp.linearEquiv 2 ℝ V).toLinearMap.toAffineMap))

theorem affineLiftG_eq (z : Z) (w : List J) (x : E) :
    affineLiftG z w x=liftG z w x := rfl

theorem liftG_lineMap (z : Z) (w : List J) (x y : E) (t : ℝ) :
    liftG z w (AffineMap.lineMap x y t) =
      AffineMap.lineMap (liftG z w x) (liftG z w y) t := by
  simp only [← affineLiftG_eq]
  exact (affineLiftG z w).apply_lineMap x y t

theorem liftG_dist (z : Z) (w : List J) (x y : E) :
    dist (liftG z w x) (liftG z w y) = a^w.length*dist x y := by
  unfold liftG
  rw [← euclideanDist_eq_PiL2,G_similarity,euclideanDist_eq_PiL2,WithLp.toLp_ofLp,WithLp.toLp_ofLp]

theorem localF_closed : IsClosed localF := by
  let _ : Finite NormalIndices := normalIndices_finite
  rw [localF,lift_model_eq]
  exact HardyTemplateTravel.model_closed inwardNormal

theorem localF_ne : localF.Nonempty := model_nonempty.image (WithLp.toLp 2)

theorem globalF_closed : IsClosed globalF :=
  HardyAnchorNetGeometry.liftC_closed HardyBranchingCertificate.literal_retained_nonempty

theorem globalF_ne : globalF.Nonempty :=
  (C_nonempty HardyBranchingCertificate.literal_retained_nonempty).image (WithLp.toLp 2)

theorem localD_pos {x : E} (hx : x∈localFᶜ) : 0<localD x :=
  (localF_closed.notMem_iff_infDist_pos localF_ne).mp hx

theorem globalD_pos {x : E} (hx : x∈globalFᶜ) : 0<globalD x :=
  (globalF_closed.notMem_iff_infDist_pos globalF_ne).mp hx

theorem localD_continuous : Continuous localD := (lipschitz_infDist_pt localF).continuous
theorem globalD_continuous : Continuous globalD := (lipschitz_infDist_pt globalF).continuous

/-- Exact scaled clearance, including every point of a local segment. -/
theorem liftG_clearance (z : Z) (w : List J) {x : E} (hx : ‖x‖≤H+2) :
    a^w.length*localD x ≤ globalD (liftG z w x) := by
  have hh := lifted_global_clearance_ge_model HardyBranchingCertificate.literal_retained_nonempty z w x hx
  rw [← lift_model_eq] at hh
  exact hh

theorem liftG_mem (z : Z) (w : List J) {x : E} (hx : ‖x‖≤H+2) (hp : 0<localD x) :
    liftG z w x∈globalFᶜ :=
  lift_model_positive_survives HardyBranchingCertificate.literal_retained_nonempty z w x hx hp

/-- The exact segment density cannot increase under the global similarity
once the modeled clearance scales by the similarity ratio. -/
theorem segment_density_lift_le (z : Z) (w : List J) (x y : E) (t : ℝ)
    (hx : ‖AffineMap.lineMap x y t‖≤H+2)
    (hp : 0<localD (AffineMap.lineMap x y t)) :
    segmentDensity globalD (liftG z w x) (liftG z w y) t≤
      segmentDensity localD x y t := by
  rw [segmentDensity,segmentDensity,liftG_dist,← liftG_lineMap]
  have hscale : 0<a^w.length := pow_pos a_pos _
  have hclear := liftG_clearance z w hx
  calc
    _ ≤ a^w.length*dist x y/(a^w.length*localD (AffineMap.lineMap x y t)) :=
      div_le_div_of_nonneg_left (mul_nonneg hscale.le dist_nonneg) (mul_pos hscale hp) hclear
    _ = _ := by field_simp [hscale.ne',hp.ne']

/-- Each actual local segment lifts to an actual global segment, retaining the
correct endpoints and with no larger integral cost. -/
theorem segment_cost_lift (z : Z) (w : List J) {S : Set E} {x y : E}
    (hseg : segment ℝ x y⊆S)
    (hrad : ∀ u∈S, ‖u‖≤H+2) (hpos : ∀ u∈S, 0<localD u)
    (hint : IntervalIntegrable (segmentDensity localD x y) volume 0 1) :
    segment ℝ (liftG z w x) (liftG z w y)⊆globalFᶜ ∧
    segmentCost globalD (liftG z w x) (liftG z w y)≤segmentCost localD x y ∧
    PolyCost globalFᶜ globalD (liftG z w x) (liftG z w y)
      (segmentCost globalD (liftG z w x) (liftG z w y)) := by
  have hseg' : segment ℝ (liftG z w x) (liftG z w y)⊆globalFᶜ := by
    intro u hu
    rw [segment_eq_image_lineMap] at hu
    obtain ⟨t,ht,rfl⟩ := hu
    have hm := hseg (lineMap_mem_segment ℝ x y ht)
    rw [← liftG_lineMap]
    exact liftG_mem z w (hrad _ hm) (hpos _ hm)
  have hi := segmentDensity_integrable globalD_continuous.continuousOn (fun u hu => globalD_pos hu) hseg'
  refine ⟨hseg',?_,PolyCost.edge hseg' hi⟩
  apply intervalIntegral.integral_mono_on zero_le_one hi hint
  intro t ht
  have hm := hseg (lineMap_mem_segment ℝ x y ht)
  exact segment_density_lift_le z w x y t (hrad _ hm) (hpos _ hm)

/-- Induction over the exact finite polygonal path: global cost no larger. -/
theorem polyCost_lift (z : Z) (w : List J) {S : Set E} {x y : E} {L : ℝ}
    (hrad : ∀ u∈S, ‖u‖≤H+2) (hpos : ∀ u∈S, 0<localD u)
    (hpath : PolyCost S localD x y L) :
    ∃ L'≤L, PolyCost globalFᶜ globalD (liftG z w x) (liftG z w y) L' := by
  induction hpath with
  | edge hseg hint =>
    have hh := segment_cost_lift z w hseg hrad hpos hint
    exact ⟨_,hh.2.1,hh.2.2⟩
  | trans p q hp hq =>
    obtain ⟨L₁,hL₁,p'⟩ := hp
    obtain ⟨L₂,hL₂,q'⟩ := hq
    exact ⟨L₁+L₂, add_le_add hL₁ hL₂,PolyCost.trans p' q'⟩

/-- Local path region is exactly the model exterior intersected with the
required closed ball; no extra trajectory hypothesis remains. -/
theorem polyCost_lift_region (z : Z) (w : List J) {x y : E} {L : ℝ}
    (hpath : PolyCost localRegion localD x y L) :
    ∃ L'≤L, PolyCost globalFᶜ globalD (liftG z w x) (liftG z w y) L' :=
  polyCost_lift z w (S := localRegion) (fun u hu => by simpa [mem_closedBall,dist_zero_right] using hu.2)
    (fun u hu => localD_pos hu.1) hpath

def anchor (z : Z) (w : List J) : E := WithLp.toLp 2 (G z w o)
def localAnchor : E := WithLp.toLp 2 o
def localChild (i : J) : E := WithLp.toLp 2 (S i o)

theorem liftG_anchor (z : Z) (w : List J) : liftG z w localAnchor=anchor z w := rfl

theorem liftG_child (z : Z) (w : List J) (i : J) : liftG z w (localChild i)=anchor z (w++[i]) := by
  unfold liftG localChild anchor
  rw [WithLp.ofLp_toLp,G_child]

/-- Every local path between the template anchor and its retained child yields
the required actual one-generation path in every periodic copy and word. -/
theorem child_path_lift (z : Z) (w : List J) (i : J) {L Lbound : ℝ}
    (hpath : PolyCost localRegion localD localAnchor (localChild i) L) (hL : L≤Lbound) :
    ∃ L'≤Lbound, PolyCost globalFᶜ globalD (anchor z w) (anchor z (w++[i])) L' := by
  obtain ⟨L',hL',hp⟩ := polyCost_lift_region z w hpath
  rw [liftG_anchor,liftG_child] at hp
  exact ⟨L',hL'.trans hL,hp⟩

/-- Polygonal quasihyperbolic sublevel ball: an actual finite path certificate,
rather than an unproved assertion about a continuous-path infimum. -/
def polyBall (x : E) (R : ℝ) : Set E :=
  {y | ∃ L≤R, PolyCost globalFᶜ globalD x y L}

theorem child_mem_polyBall (z : Z) (w : List J) (i : J) {L Lbound : ℝ}
    (hpath : PolyCost localRegion localD localAnchor (localChild i) L) (hL : L≤Lbound) :
    anchor z (w++[i])∈polyBall (anchor z w) Lbound :=
  child_path_lift z w i hpath hL

#print axioms liftG_lineMap
#print axioms liftG_dist
#print axioms liftG_clearance
#print axioms segment_density_lift_le
#print axioms segment_cost_lift
#print axioms polyCost_lift
#print axioms child_path_lift
#print axioms child_mem_polyBall
end
end HardyGlobalPathLift

end AvkhadievHardyProblem8
