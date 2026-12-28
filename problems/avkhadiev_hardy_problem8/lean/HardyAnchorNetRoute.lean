module
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetLift
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathLift
public import problems.avkhadiev_hardy_problem8.lean.HardyConvexTravel
public import problems.avkhadiev_hardy_problem8.lean.HardyBranchingBounds

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric MeasureTheory intervalIntegral
open HardyObstacleDetour HardyPeriodicAttractor HardyIFSAttractor HardyRetainedPrisms
open HardyAnchorGeometry HardyAnchorNetGeometry HardyAnchorNetLift HardyQuantitativeDetour HardyGlobalPathLift
namespace HardyAnchorNetRoute
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1024

theorem net_constants_eq : netMesh=ℓ ∧ netPadding=σ ∧ netGap=2*γ*ℓ := by
  norm_num [netMesh,netPadding,netGap,ℓ,σ,a,γ]

theorem scaled_expanded {s : ℝ} (hs : 0 < s) :
    (fun x : E3 => s • x) '' lift HardyAnchorNetGeometry.E = enlargedPrism s (s*δ) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [lift_eq_preimage] at hu
    intro j
    have hh := mem_box.mp hu j
    fin_cases j
    · change -1-δ ≤ u 0 ∧ u 0 ≤ 1+δ at hh
      change -s-s*δ ≤ s*u 0 ∧ s*u 0 ≤ s+s*δ
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hs.le,mul_le_mul_of_nonneg_left hh.2 hs.le]
    · change -1-δ ≤ u 1 ∧ u 1 ≤ 1+δ at hh
      change -s-s*δ ≤ s*u 1 ∧ s*u 1 ≤ s+s*δ
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hs.le,mul_le_mul_of_nonneg_left hh.2 hs.le]
    · change -1-δ ≤ u 2 ∧ u 2 ≤ 0+δ at hh
      change -s-s*δ ≤ s*u 2 ∧ s*u 2 ≤ s*δ
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hs.le,mul_le_mul_of_nonneg_left hh.2 hs.le]
  · intro hx
    refine ⟨s⁻¹ • x,?_,by change s • (s⁻¹ • x)=x; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]⟩
    rw [lift_eq_preimage]
    apply mem_box.mpr
    intro j
    have hh := hx j
    have hinv := inv_pos.mpr hs
    have he : s⁻¹*s=1 := inv_mul_cancel₀ hs.ne'
    have hδeq : s⁻¹*(s*δ)=δ := by rw [← mul_assoc,he,one_mul]
    fin_cases j
    · change -s-s*δ ≤ x 0 ∧ x 0 ≤ s+s*δ at hh
      change -1-δ ≤ s⁻¹*x 0 ∧ s⁻¹*x 0 ≤ 1+δ
      have h1 := mul_le_mul_of_nonneg_left hh.1 hinv.le
      have h2 := mul_le_mul_of_nonneg_left hh.2 hinv.le
      rw [mul_sub,mul_neg,he,hδeq] at h1
      rw [mul_add,he,hδeq] at h2
      exact ⟨h1,h2⟩
    · change -s-s*δ ≤ x 1 ∧ x 1 ≤ s+s*δ at hh
      change -1-δ ≤ s⁻¹*x 1 ∧ s⁻¹*x 1 ≤ 1+δ
      have h1 := mul_le_mul_of_nonneg_left hh.1 hinv.le
      have h2 := mul_le_mul_of_nonneg_left hh.2 hinv.le
      rw [mul_sub,mul_neg,he,hδeq] at h1
      rw [mul_add,he,hδeq] at h2
      exact ⟨h1,h2⟩
    · change -s-s*δ ≤ x 2 ∧ x 2 ≤ s*δ at hh
      change -1-δ ≤ s⁻¹*x 2 ∧ s⁻¹*x 2 ≤ 0+δ
      have h1 := mul_le_mul_of_nonneg_left hh.1 hinv.le
      have h2 := mul_le_mul_of_nonneg_left hh.2 hinv.le
      rw [mul_sub,mul_neg,he,hδeq] at h1
      rw [hδeq] at h2
      exact ⟨h1,by simpa using h2⟩

/-- Literal affine original and expanded families match the generic
quantitative detour frames, with actual lambda^2 mesh and padding. -/
theorem EG_original_family (z : Z) (w : List J) (hw : w.length=2) :
    EG z w '' P =
      (fun x => GE z w 0+wordRotation z w x) '' prism ℓ := by
  have he : EG z w '' P = GE z w '' prism 1 := by rw [← lift_P_prism,lift,image_image]; rfl
  rw [he,← scaled_prism ell_pos,image_image]
  congr 1
  funext x
  rw [GE_rotation_formula,hw,(wordRotation z w).map_smul]
  rfl

theorem EG_expanded_family (z : Z) (w : List J) (hw : w.length=2) :
    EG z w '' HardyAnchorNetGeometry.E =
      (fun x => GE z w 0+wordRotation z w x) '' enlargedPrism ℓ σ := by
  have he : EG z w '' HardyAnchorNetGeometry.E = GE z w '' lift HardyAnchorNetGeometry.E := by
    rw [lift,image_image]
    rfl
  rw [he,scale_constants.1,← scaled_expanded ell_pos,image_image]
  congr 1
  funext x
  rw [GE_rotation_formula,hw,(wordRotation z w).map_smul]
  rfl

def localRot (w : TwoWords) : E3 ≃ₗᵢ[ℝ] E3 := wordRotation 0 w.val
def localCenter (w : TwoWords) : E3 := GE 0 w.val 0
def periodRot (k : PeriodIndex) : E3 ≃ₗᵢ[ℝ] E3 := wordRotation k.1 k.2.val
def periodCenter (k : PeriodIndex) : E3 := GE k.1 k.2.val 0

theorem EG_zero_eq_EW (w : List J) (x : V) : EG 0 w x = EW w x := by
  rw [EG_apply,EW_apply,G_apply]
  have hc : HardyPeriodicAttractor.center T (0:Z)=0 := by
    funext j
    simp [HardyPeriodicAttractor.center]
  rw [hc,zero_add]

theorem local_orig_family (w : TwoWords) :
    familyPrism localRot localCenter netMesh w = lift (W w.val '' P) := by
  rw [net_constants_eq.1]
  change (fun x => GE 0 w.val 0+wordRotation 0 w.val x) '' prism ℓ = _
  rw [← EG_original_family 0 w.val w.property,← EW_image]
  congr 1
  exact funext (EG_zero_eq_EW w.val)

theorem local_expand_family (w : TwoWords) :
    familyEnlarged localRot localCenter netMesh netPadding w = lift (W w.val '' HardyAnchorNetGeometry.E) := by
  rw [net_constants_eq.1,net_constants_eq.2.1]
  change (fun x => GE 0 w.val 0+wordRotation 0 w.val x) '' enlargedPrism ℓ σ = _
  rw [← EG_expanded_family 0 w.val w.property,← EW_image]
  congr 1
  exact funext (EG_zero_eq_EW w.val)

theorem period_orig_family (k : PeriodIndex) :
    familyPrism periodRot periodCenter netMesh k = lift (periodicOriginal k) := by
  rw [net_constants_eq.1]
  change (fun x => GE k.1 k.2.val 0+wordRotation k.1 k.2.val x) '' prism ℓ = _
  rw [← EG_original_family k.1 k.2.val k.2.property,EG_image]
  rfl

theorem period_expand_family (k : PeriodIndex) :
    familyEnlarged periodRot periodCenter netMesh netPadding k = lift (periodicExpanded k) := by
  rw [net_constants_eq.1,net_constants_eq.2.1]
  change (fun x => GE k.1 k.2.val 0+wordRotation k.1 k.2.val x) '' enlargedPrism ℓ σ = _
  rw [← EG_expanded_family k.1 k.2.val k.2.property,EG_image]
  rfl

theorem local_family_sep (i j : TwoWords) (hne : i ≠ j)
    (p : E3) (hp : p ∈ familyPrism localRot localCenter netMesh i)
    (q : E3) (hq : q ∈ familyPrism localRot localCenter netMesh j) :
    netGap ≤ dist p q := by
  rw [local_orig_family] at hp hq
  obtain ⟨x,⟨u,hu,rfl⟩,rfl⟩ := hp
  obtain ⟨y,⟨v,hv,rfl⟩,rfl⟩ := hq
  rw [← euclideanDist_eq_PiL2,net_constants_eq.2.2]
  simpa [i.property,ℓ] using same_level_gap i.val j.val
    (i.property.trans j.property.symm) (fun h => hne (Subtype.ext h)) u v hu hv

theorem period_family_sep (i j : PeriodIndex) (hne : i ≠ j)
    (p : E3) (hp : p ∈ familyPrism periodRot periodCenter netMesh i)
    (q : E3) (hq : q ∈ familyPrism periodRot periodCenter netMesh j) :
    netGap ≤ dist p q := by
  rw [period_orig_family] at hp hq
  obtain ⟨x,⟨p0,⟨u,hu,rfl⟩,rfl⟩,rfl⟩ := hp
  obtain ⟨y,⟨q0,⟨v,hv,rfl⟩,rfl⟩,rfl⟩ := hq
  rw [← euclideanDist_eq_PiL2,net_constants_eq.2.2]
  by_cases hz : i.1=j.1
  · rw [hz,euclidean_translate]
    have hw : i.2.val ≠ j.2.val := fun h => hne (Prod.ext hz (Subtype.ext h))
    simpa [i.2.property,ℓ] using same_level_gap i.2.val j.2.val
      (i.2.property.trans j.2.property.symm) hw u v hu hv
  · have hh := normalized_other_period_gap i.1 j.1 hz i.2.val j.2.val u v hu hv
    have he : G i.1 i.2.val ((G i.1 i.2.val).symm (G j.1 j.2.val v)) = G j.1 j.2.val v :=
      (G _ _).apply_symm_apply _
    change 2*γ*ℓ ≤ euclideanDist (G i.1 i.2.val u) (G j.1 j.2.val v)
    rw [← he,G_similarity,i.2.property]
    have hmin : 2*γ ≤ T-4 := by unfold γ T; norm_num
    have hmul := mul_le_mul_of_nonneg_left (hmin.trans hh) (pow_nonneg a_pos.le 2)
    unfold ℓ
    nlinarith

/-- All actual complementary points have a depth-two original prism in
the periodic family. Therefore the far detour has no external point
hypothesis to check. -/
theorem period_family_cover {x : E3} (hx : x ∈ globalF) :
    ∃ k : PeriodIndex, x ∈ familyPrism periodRot periodCenter netMesh k := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨z,f,hf,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨w,u,hw,hu,he⟩ := F_word_cover 2 hf
  let k : PeriodIndex := (z,⟨w,hw⟩)
  refine ⟨k,?_⟩
  rw [period_orig_family]
  exact ⟨center T z+f,⟨f,⟨u,F_subset_P hu,he⟩,rfl⟩,rfl⟩

theorem period_family_meets (hne : Nonempty J) (k : PeriodIndex) :
    (globalF ∩ familyPrism periodRot periodCenter netMesh k).Nonempty := by
  obtain ⟨f,hf⟩ := F_nonempty hne
  refine ⟨WithLp.toLp 2 (G k.1 k.2.val f),?_,?_⟩
  · exact ⟨G k.1 k.2.val f,mem_iUnion.mpr ⟨k.1,W k.2.val f,F_word_image_subset k.2.val (mem_image_of_mem _ hf),rfl⟩,rfl⟩
  · rw [period_orig_family]
    exact ⟨G k.1 k.2.val f,⟨W k.2.val f,⟨f,F_subset_P hf,rfl⟩,rfl⟩,rfl⟩

/-- Far-away case: actual global path from a point with clearance >=theta
to a period's central small-height endpoint, with exact cost <2^576. -/
theorem far_detour (x : E3) (hfar : θ ≤ globalD x) :
    ∃ z : Z, ∃ L < (2:ℝ)^576,
      PolyCost globalFᶜ globalD x (WithLp.toLp 2 (center T z+θe)) L := by
  let hne := HardyBranchingCertificate.literal_retained_nonempty
  obtain ⟨z,hz⟩ := nearest_grid_segment (WithLp.ofLp x)
  let y : E3 := WithLp.toLp 2 (center T z+θe)
  have hy : 4*netMesh < infDist y globalF := by
    have he : y = liftG z [] (WithLp.toLp 2 θe) := by rfl
    rw [he]
    have hh := liftG_clearance z [] (x := WithLp.toLp 2 θe) (by
      change ‖(WithLp.toLp 2 θe : E3)‖ ≤ H+2
      rw [← dist_zero_right,← euclideanDist_eq_PiL2]
      change euclideanDist θe 0 ≤ H+2
      rw [θe_norm]
      unfold θ H; norm_num)
    simp only [List.length_nil,pow_zero,one_mul] at hh
    have hθ : θ ≤ localD (WithLp.toLp 2 θe) := by
      change θ ≤ dE θe model
      apply dE_lower model_nonempty
      intro q hq
      have hd := euclidean_coord θe q 2
      change |θ-q 2| ≤ _ at hd
      rw [abs_of_nonneg (by linarith [hq.1,θ_pos] : 0 ≤ θ-q 2)] at hd
      linarith [hq.1]
    rw [net_constants_eq.1]
    exact scale_constants.2.2.2.2.2.trans_le (hθ.trans hh)
  have hx : 4*netMesh < infDist x globalF := by rw [net_constants_eq.1]; exact scale_constants.2.2.2.2.2.trans_le hfar
  have hlen : dist x y ≤ (2:ℝ)^24 := by
    rw [← WithLp.toLp_ofLp 2 x,← euclideanDist_eq_PiL2]
    exact hz
  have hloc : LocallyFinite (familyEnlarged periodRot periodCenter netMesh netPadding) := by
    have heq : familyEnlarged periodRot periodCenter netMesh netPadding = fun k => lift (periodicExpanded k) :=
      funext period_expand_family
    rw [heq]
    exact lift_periodicExpanded_locallyFinite
  obtain ⟨L,hL,hcost,hpath⟩ := explicit_net_detour periodRot periodCenter
    period_family_sep hloc globalF globalF_closed globalF_ne (period_family_meets hne)
    x y hx hy (fun q hq p hp h => by obtain ⟨k,hk⟩ := period_family_cover hp; exact (h k hk).elim) hlen
  exact ⟨z,L,hcost,hpath⟩

/-- The actual complementary set in a chosen word's normalized coordinate
system, with its exact Euclidean distance. -/
def normF (z : Z) (w : List J) : Set E3 := (GE z w).symm '' globalF
def normD (z : Z) (w : List J) (x : E3) : ℝ := infDist x (normF z w)

theorem normF_closed (z : Z) (w : List J) : IsClosed (normF z w) :=
  (GE z w).symm.toHomeomorph.isClosedMap globalF globalF_closed

theorem normF_nonempty (z : Z) (w : List J) : (normF z w).Nonempty :=
  globalF_ne.image _

theorem mem_normF_iff (z : Z) (w : List J) (x : E3) :
    x ∈ normF z w ↔ GE z w x ∈ globalF := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [(GE z w).apply_symm_apply]
  · intro hx
    exact ⟨GE z w x,hx,(GE z w).symm_apply_apply _⟩

theorem normD_scale (z : Z) (w : List J) (x : E3) :
    globalD (GE z w x) = a^w.length*normD z w x := by
  obtain ⟨y,hy,hdy⟩ := globalF_closed.exists_infDist_eq_dist globalF_ne (GE z w x)
  obtain ⟨q,hq,hdq⟩ := (normF_closed z w).exists_infDist_eq_dist (normF_nonempty z w) x
  have hq' := (mem_normF_iff z w q).mp hq
  have h1 := infDist_le_dist_of_mem (x := GE z w x) hq'
  rw [GE_similarity,← hdq] at h1
  have hy' : (GE z w).symm y ∈ normF z w := mem_image_of_mem _ hy
  have h2 := infDist_le_dist_of_mem (x := x) hy'
  have he : GE z w ((GE z w).symm y) = y := (GE _ _).apply_symm_apply _
  have h3 : dist (GE z w x) y = a^w.length*dist x ((GE z w).symm y) := by
    calc
      _ = dist (GE z w x) (GE z w ((GE z w).symm y)) := congrArg _ he.symm
      _ = _ := GE_similarity _ _ _ _
  rw [h3] at hdy
  unfold globalD normD
  exact le_antisymm h1 (by rw [hdy]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg a_pos.le _))

theorem normF_contains_F (z : Z) (w : List J) : lift F ⊆ normF z w := by
  rintro _ ⟨f,hf,rfl⟩
  apply (mem_normF_iff z w _).mpr
  change WithLp.toLp 2 (G z w f) ∈ globalF
  exact ⟨G z w f,mem_iUnion.mpr ⟨z,W w f,F_word_image_subset w (mem_image_of_mem _ hf),rfl⟩,rfl⟩

theorem local_family_meets (z : Z) (w : List J) (v : TwoWords) :
    (normF z w ∩ familyPrism localRot localCenter netMesh v).Nonempty := by
  obtain ⟨f,hf⟩ := F_nonempty HardyBranchingCertificate.literal_retained_nonempty
  refine ⟨WithLp.toLp 2 (W v.val f),?_,?_⟩
  · exact normF_contains_F z w ⟨W v.val f,F_word_image_subset v.val (mem_image_of_mem _ hf),rfl⟩
  · rw [local_orig_family]
    exact ⟨W v.val f,⟨f,F_subset_P hf,rfl⟩,rfl⟩

theorem local_family_locallyFinite :
    LocallyFinite (familyEnlarged localRot localCenter netMesh netPadding) := by
  let _ : Finite J := sites_finite
  let _ : Finite TwoWords := finite_words J 2
  exact locallyFinite_of_finite _

/-- External normalized complementary points stay at distance sigma from
the entire local detour buffer. Points in the current word's own F are
covered by a depth-two original prism, so cannot be external. -/
theorem normalized_external_clearance (z : Z) (w : List J)
    {q p : E3} (hq : q ∈ lift nearRoot) (hp : p ∈ normF z w)
    (hExternal : ∀ i : TwoWords, p ∉ familyPrism localRot localCenter netMesh i) :
    netPadding ≤ dist q p := by
  obtain ⟨x,⟨r,hr,hxr⟩,rfl⟩ := hq
  obtain ⟨y,hy,rfl⟩ := hp
  obtain ⟨Y,hyC,rfl⟩ := hy
  obtain ⟨z',f,hf,rfl⟩ := mem_iUnion.mp hyC
  obtain ⟨v,u,hv,hu,he⟩ := F_word_cover w.length hf
  have heG : G z' v u = center T z'+f := by rw [G_apply,he]
  have hInv : (GE z w).symm (WithLp.toLp 2 (center T z'+f)) =
      WithLp.toLp 2 ((G z w).symm (G z' v u)) := by
    apply (GE z w).injective
    rw [(GE z w).apply_symm_apply,GE_apply,WithLp.ofLp_toLp,(G z w).apply_symm_apply,heG]
  rw [hInv,← euclideanDist_eq_PiL2,net_constants_eq.2.1]
  by_cases hz : z=z'
  · subst z'
    by_cases hw : w=v
    · subst v
      exfalso
      obtain ⟨t,t0,ht,htF,hte⟩ := F_word_cover 2 hu
      apply hExternal ⟨t,ht⟩
      rw [hInv,(G z w).symm_apply_apply,local_orig_family]
      exact ⟨u,⟨t0,F_subset_P htF,hte⟩,rfl⟩
    · exact scale_constants.2.2.2.1.le.trans (near_P_remote_clearance z z w v hv.symm (Or.inr hw) hr (F_subset_P hu) hxr)
  · exact scale_constants.2.2.2.1.le.trans (near_P_remote_clearance z z' w v hv.symm (Or.inl hz) hr (F_subset_P hu) hxr)

/-- Normalized detour in the actual normalized complement, with exact cost
bounded by 2^576. -/
theorem near_normalized_detour (z : Z) (w : List J) (x : V)
    (hx : x ∈ nearRoot) (hclear : θ*a ≤ normD z w (WithLp.toLp 2 x)) :
    ∃ L < (2:ℝ)^576, PolyCost (normF z w)ᶜ (normD z w)
      (WithLp.toLp 2 x) (WithLp.toLp 2 θe) L := by
  let X : E3 := WithLp.toLp 2 x
  let Y : E3 := WithLp.toLp 2 θe
  have hxD : 4*netMesh < infDist X (normF z w) := by
    rw [net_constants_eq.1]
    exact scale_constants.2.1.trans_le hclear
  have hθ : θ ≤ normD z w Y := by
    have hh := global_clearance_ge_model HardyBranchingCertificate.literal_retained_nonempty z w θe
      (by rw [θe_norm]; unfold θ H; norm_num)
    have hmodel : θ ≤ dE θe model := by
      apply dE_lower model_nonempty
      intro q hq
      have hd := euclidean_coord θe q 2
      change |θ-q 2| ≤ _ at hd
      rw [abs_of_nonneg (by linarith [hq.1,θ_pos] : 0 ≤ θ-q 2)] at hd
      linarith [hq.1]
    change a^w.length*dE θe model ≤ globalD (GE z w Y) at hh
    rw [normD_scale] at hh
    exact hmodel.trans (le_of_mul_le_mul_left hh (pow_pos a_pos _))
  have hyD : 4*netMesh < infDist Y (normF z w) := by
    rw [net_constants_eq.1]
    exact scale_constants.2.2.2.2.2.trans_le hθ
  have hX : X ∈ lift nearRoot := ⟨x,hx,rfl⟩
  have hY : Y ∈ lift nearRoot := ⟨θe,theta_mem_nearRoot,rfl⟩
  have hseg := (lift_convex nearRoot_convex).segment_subset hX hY
  have hExtra : ∀ q ∈ segment ℝ X Y ∪ (⋃ i, familyEnlarged localRot localCenter netMesh netPadding i),
      ∀ p ∈ normF z w, (∀ i, p ∉ familyPrism localRot localCenter netMesh i) → netPadding ≤ dist q p := by
    intro q hq p hp hP
    have hq' : q ∈ lift nearRoot := by
      rcases hq with hq|hq
      · exact hseg hq
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hq
        rw [local_expand_family] at hi
        exact image_mono (expanded_depth_two_in_nearRoot i.property) hi
    exact normalized_external_clearance z w hq' hp hP
  obtain ⟨L,hL,hcost,hpath⟩ := explicit_net_detour localRot localCenter
    local_family_sep local_family_locallyFinite (normF z w) (normF_closed z w) (normF_nonempty z w)
    (local_family_meets z w) X Y hxD hyD hExtra
    (by change dist (WithLp.toLp 2 x : E3) (WithLp.toLp 2 θe) ≤ _; rw [← euclideanDist_eq_PiL2]; exact nearRoot_segment_bound hx)
  exact ⟨L,hcost,hpath⟩

/-- Exact cost preservation for a normalized segment under the actual
similarity; both distance and actual normalized clearance scale equally. -/
theorem segment_cost_norm_lift (z : Z) (w : List J) {p q : E3}
    (_hseg : segment ℝ p q ⊆ (normF z w)ᶜ) :
    segmentCost globalD (GE z w p) (GE z w q) = segmentCost (normD z w) p q := by
  unfold segmentCost
  apply intervalIntegral.integral_congr
  intro t ht
  have hscale := pow_pos a_pos w.length
  have he : GE z w (AffineMap.lineMap p q t) =
      AffineMap.lineMap (GE z w p) (GE z w q) t := (GE z w).toAffineEquiv.toAffineMap.apply_lineMap p q t
  rw [segmentDensity,segmentDensity,GE_similarity,← he,normD_scale]
  exact mul_div_mul_left _ _ hscale.ne'

theorem norm_path_lift (z : Z) (w : List J) {p q : E3} {L : ℝ}
    (hpath : PolyCost (normF z w)ᶜ (normD z w) p q L) :
    PolyCost globalFᶜ globalD (GE z w p) (GE z w q) L := by
  induction hpath with
  | @edge p q hseg hint =>
    have hglobal : segment ℝ (GE z w p) (GE z w q) ⊆ globalFᶜ := by
      rw [segment_eq_image_lineMap]
      rintro _ ⟨t,ht,rfl⟩
      have hm := hseg (lineMap_mem_segment ℝ p q ht)
      have he : GE z w (AffineMap.lineMap p q t) = AffineMap.lineMap (GE z w p) (GE z w q) t :=
        (GE z w).toAffineEquiv.toAffineMap.apply_lineMap p q t
      rw [← he]
      exact fun h => hm ((mem_normF_iff z w _).mpr h)
    have hI := segmentDensity_integrable globalD_continuous.continuousOn (fun x hx => globalD_pos hx) hglobal
    rw [← segment_cost_norm_lift z w hseg]
    exact PolyCost.edge hglobal hI
  | trans p q hp hq => exact hp.trans hq

/-- Near-away case: choose exact closest point and word, obtain normalized
detour, then transfer exact cost back to actual periodic domain. -/
theorem near_detour (x : E3) (hx : x ∈ globalFᶜ) (hnear : globalD x < θ) :
    ∃ (z : Z) (w : List J) (L : ℝ), L < (2:ℝ)^576 ∧
      PolyCost globalFᶜ globalD x (GE z w (WithLp.toLp 2 θe)) L := by
  have hx' : WithLp.ofLp x ∈ Cᶜ := by
    intro h
    exact hx ⟨WithLp.ofLp x,h,WithLp.toLp_ofLp 2 x⟩
  obtain ⟨z,w,f,hf,hd,hlo,hhi,hdn⟩ :=
    near_complement_normalization HardyBranchingCertificate.literal_retained_nonempty hx'
      (show dE (WithLp.ofLp x) C < θ from by unfold dE; rw [WithLp.toLp_ofLp]; exact hnear)
  let u := (G z w).symm (WithLp.ofLp x)
  have hu : u ∈ nearRoot := ⟨f,F_subset_P hf,by exact (hdn.trans_le hhi.le)⟩
  have he : GE z w (WithLp.toLp 2 u) = x := by
    rw [GE_apply,WithLp.ofLp_toLp]
    change WithLp.toLp 2 (G z w ((G z w).symm (WithLp.ofLp x))) = x
    rw [(G z w).apply_symm_apply,WithLp.toLp_ofLp]
  have hclear : θ*a ≤ normD z w (WithLp.toLp 2 u) := by
    have hh := normD_scale z w (WithLp.toLp 2 u)
    rw [he] at hh
    have hD : globalD x = dE (WithLp.ofLp x) C := by unfold dE globalD globalF; rw [WithLp.toLp_ofLp]
    rw [← hD] at hlo
    have hlo' := (le_div_iff₀ (pow_pos a_pos w.length)).mp hlo
    exact le_of_mul_le_mul_left (by nlinarith [hlo',hh]) (pow_pos a_pos _)
  obtain ⟨L,hL,hp⟩ := near_normalized_detour z w u hu hclear
  have hp' := norm_path_lift z w hp
  rw [he] at hp'
  exact ⟨z,w,L,hL,hp'⟩

/-- The modeled clearance on any positive vertical axis point is at least
its height by the definition of the complement. -/
theorem axis_model_clearance (t : ℝ) (ht : 0 ≤ t) :
    t ≤ localD (HardySphereNormals.axis t) := by
  change t ≤ dE ![0,0,t] model
  apply dE_lower model_nonempty
  intro q hq
  have hh := euclidean_coord (![0,0,t] : V) q 2
  change |t-q 2| ≤ _ at hh
  rw [abs_of_nonneg (by linarith [hq.1] : 0 ≤ t-q 2)] at hh
  linarith [hq.1]

theorem θ_lt_H : θ < H := by unfold θ H; norm_num

/-- The vertical ascent from theta to H has exact segment cost at most
log(H/theta), below 30. -/
theorem local_ascent : ∃ L ≤ 30, PolyCost localRegion localD
    (WithLp.toLp 2 θe) localAnchor L := by
  let X := HardySphereNormals.axis θ
  let Y := HardySphereNormals.axis H
  have hseg : segment ℝ X Y ⊆ localRegion := by
    rw [segment_eq_image_lineMap]
    rintro u ⟨t,ht,rfl⟩
    change AffineMap.lineMap (HardySphereNormals.axis θ) (HardySphereNormals.axis H) t ∈ _
    rw [HardyTemplateTravel.axis_line]
    let r := θ+(H-θ)*t
    have hr : 0 < r := by
      dsimp [r]
      linarith [θ_pos,mul_nonneg (sub_nonneg.mpr θ_lt_H.le) ht.1]
    have hrH : r ≤ H := by
      dsimp [r]
      nlinarith [mul_nonneg (sub_nonneg.mpr θ_lt_H.le) (sub_nonneg.mpr ht.2)]
    refine ⟨(localF_closed.notMem_iff_infDist_pos localF_ne).mpr (hr.trans_le (axis_model_clearance r hr.le)),?_⟩
    change dist (HardySphereNormals.axis r) 0 ≤ H+2
    have hzero : (0:E3)=HardySphereNormals.axis 0 := by ext j; fin_cases j <;> rfl
    rw [hzero,HardyTemplateTravel.axis_dist,sub_zero,abs_of_pos hr]
    linarith
  have hint : IntervalIntegrable (segmentDensity localD X Y) volume 0 1 :=
    segmentDensity_integrable (S := localRegion) localD_continuous.continuousOn
      (fun u hu => localD_pos hu.1) hseg
  let L := segmentCost localD X Y
  have hL : L ≤ Real.log (H/θ) := by
    unfold L segmentCost
    have hpos (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0 < θ+(H-θ)*t := by
      linarith [θ_pos,mul_nonneg (sub_nonneg.mpr θ_lt_H.le) ht.1]
    let f : ℝ→ℝ := fun t => (H-θ)*(θ+(H-θ)*t)⁻¹
    have hf : ContinuousOn f (uIcc (0:ℝ) 1) := by
      have hlin : Continuous (fun t : ℝ => θ+(H-θ)*t) := continuous_const.add (continuous_const.mul continuous_id)
      apply ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ hlin.continuousOn ?_)
      intro t ht
      exact (hpos t (by rwa [uIcc_of_le zero_le_one] at ht)).ne'
    calc
      _ ≤ ∫ t in (0:ℝ)..1, f t := by
        apply intervalIntegral.integral_mono_on zero_le_one hint (hf.intervalIntegrable)
        intro t ht
        unfold segmentDensity X Y
        rw [HardyTemplateTravel.axis_dist,abs_of_neg (sub_neg.mpr θ_lt_H),HardyTemplateTravel.axis_line,div_eq_mul_inv]
        have hclear := axis_model_clearance (θ+(H-θ)*t) (hpos t ht).le
        have hratio := inv_anti₀ (hpos t ht) hclear
        change _ ≤ (H-θ)*(θ+(H-θ)*t)⁻¹
        rw [neg_sub]
        exact mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr θ_lt_H.le)
      _ = Real.log (H/θ) := by
        unfold f
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_mul _ (sub_ne_zero.mpr θ_lt_H.ne') θ]
        simp only [mul_zero,add_zero,mul_one,smul_eq_mul]
        rw [show θ+(H-θ)=H by ring,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr θ_lt_H.ne'),one_mul,
          integral_inv_of_pos θ_pos H_pos]
  have hlog : Real.log (H/θ) < 30 := by
    have he : H/θ = (2:ℝ)^42 := by unfold H θ; norm_num
    rw [he,Real.log_pow]
    norm_num
    linarith only [HardyBranchingBounds.log_two_lt]
  exact ⟨L,hL.trans hlog.le,PolyCost.edge hseg hint⟩

/-- Every periodic word's central vertical ascent is an actual global
polygonal path with cost no larger than the exact modeled bound 30. -/
theorem global_ascent (z : Z) (w : List J) :
    ∃ L ≤ 30, PolyCost globalFᶜ globalD (GE z w (WithLp.toLp 2 θe)) (anchor z w) L := by
  obtain ⟨L,hL,hp⟩ := local_ascent
  obtain ⟨K,hK,hq⟩ := polyCost_lift_region z w hp
  exact ⟨K,hK.trans hL,hq⟩

/-- The actual literal domain has a finite polygonal quasihyperbolic anchor
net of radius D=2^580. Every point of Omega is joined to a periodic word
anchor by an exact PolyCost certificate, without geometric net premises. -/
theorem actual_covering_net (x : E3) (hx : x ∈ globalFᶜ) :
    ∃ (z : Z) (w : List J) (L : ℝ), L < (2:ℝ)^580 ∧
      PolyCost globalFᶜ globalD x (anchor z w) L := by
  by_cases h : globalD x < θ
  · obtain ⟨z,w,L,hL,hp⟩ := near_detour x hx h
    obtain ⟨A,hA,hq⟩ := global_ascent z w
    obtain ⟨K,hK,hr⟩ := explicit_net_append hL hA hp hq
    exact ⟨z,w,K,hK,hr⟩
  · obtain ⟨z,L,hL,hp⟩ := far_detour x (le_of_not_gt h)
    obtain ⟨A,hA,hq⟩ := global_ascent z []
    obtain ⟨K,hK,hr⟩ := explicit_net_append hL hA hp hq
    exact ⟨z,[],K,hK,hr⟩

theorem actual_covering_polyBall (x : E3) (hx : x ∈ globalFᶜ) :
    ∃ (z : Z) (w : List J), anchor z w ∈ polyBall x ((2:ℝ)^580) := by
  obtain ⟨z,w,L,hL,hp⟩ := actual_covering_net x hx
  exact ⟨z,w,L,hL.le,hp⟩

/-- The anchor-cover is also available in the anchor-to-point orientation
needed by weighted path averaging. Reversing each Euclidean segment preserves
its exact quasihyperbolic integral. -/
theorem global_polyCost_symm {x y : E3} {L : ℝ}
    (hpath : PolyCost globalFᶜ globalD x y L) :
    PolyCost globalFᶜ globalD y x L := by
  induction hpath with
  | @edge x y hseg hint =>
    have hseg' : segment ℝ y x ⊆ globalFᶜ := by rwa [segment_symm]
    have hint' := segmentDensity_integrable globalD_continuous.continuousOn
      (fun z hz => globalD_pos hz) hseg'
    rw [HardyTemplateTravel.segment_cost_comm globalD x y]
    exact .edge hseg' hint'
  | @trans x y z L₁ L₂ _ _ hp hq =>
    rw [add_comm]
    exact hq.trans hp

theorem actual_anchor_cover (x : E3) (hx : x ∈ globalFᶜ) :
    ∃ (z : Z) (w : List J), x ∈ polyBall (anchor z w) ((2:ℝ)^580) := by
  obtain ⟨z,w,L,hL,hp⟩ := actual_covering_net x hx
  exact ⟨z,w,L,hL.le,global_polyCost_symm hp⟩

#print axioms global_polyCost_symm
#print axioms actual_anchor_cover
#print axioms axis_model_clearance
#print axioms local_ascent
#print axioms global_ascent
#print axioms actual_covering_net
#print axioms actual_covering_polyBall
#print axioms normD_scale
#print axioms normalized_external_clearance
#print axioms near_normalized_detour
#print axioms segment_cost_norm_lift
#print axioms norm_path_lift
#print axioms near_detour
#print axioms scaled_expanded
#print axioms EG_original_family
#print axioms EG_expanded_family
#print axioms local_orig_family
#print axioms local_expand_family
#print axioms period_orig_family
#print axioms period_expand_family
#print axioms local_family_sep
#print axioms period_family_sep
#print axioms period_family_cover
#print axioms period_family_meets
#print axioms far_detour
end
end HardyAnchorNetRoute

end AvkhadievHardyProblem8
