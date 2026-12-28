module
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetGeometry
public import problems.avkhadiev_hardy_problem8.lean.HardyQuantitativeDetour

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric MeasureTheory
open HardyObstacleDetour HardyPeriodicAttractor HardyIFSAttractor HardyRetainedPrisms
open HardyAnchorGeometry HardyAnchorNetGeometry HardyQuantitativeDetour
namespace HardyAnchorNetLift
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def coordToEuclid : V ≃ᴬ[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousAffineEquiv

def EW (w : List J) : V ≃ᴬ[ℝ] E3 := (W w).trans coordToEuclid

def EG (z : Z) (w : List J) : V ≃ᴬ[ℝ] E3 := (G z w).trans coordToEuclid

theorem EW_apply (w : List J) (x : V) : EW w x = WithLp.toLp 2 (W w x) := rfl
theorem EG_apply (z : Z) (w : List J) (x : V) : EG z w x = WithLp.toLp 2 (G z w x) := rfl

theorem EW_image (w : List J) (A : Set V) : EW w '' A = lift (W w '' A) := by
  rw [lift,image_image]
  rfl

theorem EG_image (z : Z) (w : List J) (A : Set V) :
    EG z w '' A = lift (translated T (W w '' A) z) := by
  rw [lift,translated,image_image,image_image]
  rfl

theorem lift_closed {A : Set V} (hA : IsClosed A) : IsClosed (lift A) := by
  rw [lift_eq_preimage]
  exact hA.preimage ofLp_continuous

theorem lift_convex {A : Set V} (hA : Convex ℝ A) : Convex ℝ (lift A) := by
  exact hA.affine_image coordToEuclid.toAffineEquiv.toAffineMap

theorem lift_disjoint {A B : Set V} (h : Disjoint A B) : Disjoint (lift A) (lift B) := by
  rw [lift_eq_preimage,lift_eq_preimage]
  exact h.preimage _

theorem lift_interior (A : Set V) : lift (interior A) = interior (lift A) :=
  coordToEuclid.toHomeomorph.image_interior A

theorem lift_periodicExpanded_locallyFinite :
    LocallyFinite (fun k : PeriodIndex => lift (periodicExpanded k)) := by
  simpa only [lift_eq_preimage] using periodic_expanded_locallyFinite.preimage_continuous ofLp_continuous

/-- The lifted depth-two affine box retains its exact coordinate shape and
Euclidean diameter <=4ℓ. -/
theorem EW_expanded_diameter {w : List J} (hw : w.length=2)
    {x y : E3} (hx : x ∈ EW w '' HardyAnchorNetGeometry.E)
    (hy : y ∈ EW w '' HardyAnchorNetGeometry.E) : dist x y ≤ 4*ℓ := by
  rw [EW_image] at hx hy
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  rw [← euclideanDist_eq_PiL2]
  exact expanded_depth_two_diameter hw hp hq

theorem EG_expanded_diameter (z : Z) {w : List J} (hw : w.length=2)
    {x y : E3} (hx : x ∈ EG z w '' HardyAnchorNetGeometry.E)
    (hy : y ∈ EG z w '' HardyAnchorNetGeometry.E) : dist x y ≤ 4*ℓ := by
  rw [EG_image] at hx hy
  obtain ⟨p,⟨u,hu,rfl⟩,rfl⟩ := hx
  obtain ⟨q,⟨v,hv,rfl⟩,rfl⟩ := hy
  rw [← euclideanDist_eq_PiL2,euclidean_translate]
  exact expanded_depth_two_diameter hw hu hv

/-- Actual Euclidean self-affine map associated with any period and word. -/
def GE (z : Z) (w : List J) : E3 ≃ᴬ[ℝ] E3 :=
  coordToEuclid.symm.trans (EG z w)

theorem GE_apply (z : Z) (w : List J) (x : E3) :
    GE z w x = WithLp.toLp 2 (G z w (WithLp.ofLp x)) := rfl

theorem GE_similarity (z : Z) (w : List J) (x y : E3) :
    dist (GE z w x) (GE z w y) = a^w.length*dist x y := by
  rw [GE_apply,GE_apply,← euclideanDist_eq_PiL2,G_similarity,euclideanDist_eq_PiL2]

theorem GE_linear_norm (z : Z) (w : List J) (x : E3) :
    ‖(GE z w).toAffineEquiv.linear x‖ = a^w.length*‖x‖ := by
  have he := (GE z w).toAffineEquiv.map_vadd 0 x
  change GE z w (x+0) = (GE z w).toAffineEquiv.linear x+GE z w 0 at he
  rw [add_zero] at he
  have hm := GE_similarity z w x 0
  rw [he,dist_zero_right] at hm
  have hadd : dist ((GE z w).toAffineEquiv.linear x+GE z w 0) (GE z w 0) =
      ‖(GE z w).toAffineEquiv.linear x‖ := by rw [dist_eq_norm,add_sub_cancel_right]
  rwa [hadd] at hm

/-- Exact Euclidean rotation (orthogonal linear isometry) underlying the
actual affine word map, with its dilation divided out. -/
def wordRotation (z : Z) (w : List J) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.mk
    ((GE z w).toAffineEquiv.linear.trans
      (LinearEquiv.smulOfNeZero ℝ E3 (a^w.length)⁻¹ (inv_ne_zero (pow_pos a_pos _).ne'))) (by
      intro x
      change ‖(a^w.length)⁻¹ • (GE z w).toAffineEquiv.linear x‖ = ‖x‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos a_pos _)),GE_linear_norm]
      rw [← mul_assoc,inv_mul_cancel₀ (pow_pos a_pos _).ne',one_mul])

theorem GE_rotation_formula (z : Z) (w : List J) (x : E3) :
    GE z w x = GE z w 0 + a^w.length • wordRotation z w x := by
  have he := (GE z w).toAffineEquiv.map_vadd 0 x
  change GE z w (x+0) = (GE z w).toAffineEquiv.linear x+GE z w 0 at he
  rw [add_zero] at he
  rw [he]
  change _ = _ + a^w.length • ((a^w.length)⁻¹ • (GE z w).toAffineEquiv.linear x)
  rw [smul_smul,mul_inv_cancel₀ (pow_pos a_pos _).ne',one_smul,add_comm]

theorem lift_P_prism : lift P = prism 1 := by
  rw [lift_eq_preimage]
  ext x
  change WithLp.ofLp x ∈ P ↔ x ∈ coordBox (WithLp.toLp 2 ![-(1:ℝ),-1,-1]) (WithLp.toLp 2 ![1,1,0])
  rw [mem_box]
  rfl

theorem scaled_prism {s : ℝ} (hs : 0 < s) : (fun x : E3 => s • x) '' prism 1 = prism s := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    change ∀ j, (WithLp.toLp 2 ![-s,-s,-s] : E3) j ≤ (s • u) j ∧
      (s • u) j ≤ (WithLp.toLp 2 ![s,s,0] : E3) j
    intro j
    have hh := hu j
    fin_cases j
    · change -1 ≤ u 0 ∧ u 0 ≤ 1 at hh
      change -s ≤ s*u 0 ∧ s*u 0 ≤ s
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hs.le,mul_le_mul_of_nonneg_left hh.2 hs.le]
    · change -1 ≤ u 1 ∧ u 1 ≤ 1 at hh
      change -s ≤ s*u 1 ∧ s*u 1 ≤ s
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hs.le,mul_le_mul_of_nonneg_left hh.2 hs.le]
    · change -1 ≤ u 2 ∧ u 2 ≤ 0 at hh
      change -s ≤ s*u 2 ∧ s*u 2 ≤ 0
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hs.le,mul_le_mul_of_nonneg_left hh.2 hs.le]
  · intro hx
    refine ⟨s⁻¹ • x,?_,by change s • (s⁻¹ • x)=x; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]⟩
    intro j
    have hh := hx j
    have hinv := inv_pos.mpr hs
    have he : s⁻¹*s=1 := inv_mul_cancel₀ hs.ne'
    fin_cases j
    · change -(1:ℝ) ≤ s⁻¹*x 0 ∧ s⁻¹*x 0 ≤ 1
      change -s ≤ x 0 ∧ x 0 ≤ s at hh
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hinv.le,mul_le_mul_of_nonneg_left hh.2 hinv.le]
    · change -(1:ℝ) ≤ s⁻¹*x 1 ∧ s⁻¹*x 1 ≤ 1
      change -s ≤ x 1 ∧ x 1 ≤ s at hh
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hinv.le,mul_le_mul_of_nonneg_left hh.2 hinv.le]
    · change -(1:ℝ) ≤ s⁻¹*x 2 ∧ s⁻¹*x 2 ≤ 0
      change -s ≤ x 2 ∧ x 2 ≤ 0 at hh
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hinv.le,mul_le_mul_of_nonneg_left hh.2 hinv.le]

theorem actual_prism_volume (z : Z) (w : List J) :
    volume (EG z w '' P) = ENNReal.ofReal (4*(a^w.length)^3) := by
  have hI : EG z w '' P = GE z w '' prism 1 := by
    rw [← lift_P_prism,lift,image_image]
    rfl
  rw [hI]
  let s := a^w.length
  have hs : 0 < s := pow_pos a_pos _
  have he : GE z w '' prism 1 =
      (fun x => GE z w 0 + wordRotation z w x) '' prism s := by
    rw [← scaled_prism hs,image_image]
    congr 1
    funext x
    rw [GE_rotation_formula]
    rw [(wordRotation z w).map_smul]
  rw [he]
  exact affine_prism_volume s hs (wordRotation z w) (GE z w 0)

theorem global_original_volume (k : PeriodIndex) :
    volume (lift (periodicOriginal k)) = ENNReal.ofReal (4*ℓ^3) := by
  unfold periodicOriginal
  rw [← EG_image]
  simpa [k.2.property,ℓ] using actual_prism_volume k.1 k.2.val

theorem local_original_volume (w : List J) (hw : w.length=2) :
    volume (lift (W w '' P)) = ENNReal.ofReal (4*ℓ^3) := by
  have hh := actual_prism_volume (0:Z) w
  rw [hw] at hh
  have he : EG 0 w '' P = lift (W w '' P) := by
    have hm : (fun x => EG 0 w x) = fun x => EW w x := by
      funext x
      rw [EG_apply,EW_apply,G_apply]
      have hc : HardyPeriodicAttractor.center T (0:Z) = 0 := by
        funext j
        simp [HardyPeriodicAttractor.center]
      rw [hc,zero_add]
    rw [← EW_image]
    exact congrArg (fun f : V → E3 => f '' P) hm
  rwa [he] at hh

#print axioms EW_image
#print axioms EG_image
#print axioms lift_periodicExpanded_locallyFinite
#print axioms EW_expanded_diameter
#print axioms EG_expanded_diameter
#print axioms GE_similarity
#print axioms GE_linear_norm
#print axioms GE_rotation_formula
#print axioms scaled_prism
#print axioms actual_prism_volume
#print axioms global_original_volume
#print axioms local_original_volume
end
end HardyAnchorNetLift

end AvkhadievHardyProblem8
