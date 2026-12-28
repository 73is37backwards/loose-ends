module
public import problems.avkhadiev_hardy_problem8.lean.HardyRetainedPrisms

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric
open HardyObstacleDetour HardyPeriodicAttractor HardyIFSAttractor HardyRetainedPrisms
namespace HardyAnchorGeometry
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev J := RetainedSites inwardNormal
def a : ℝ := (2:ℝ)^(-256:ℤ)
def γ : ℝ := (2:ℝ)^(-20:ℤ)
def H : ℝ := 2^12
def T : ℝ := 2^20
def o : V := ![0,0,H]
abbrev P : Set V := box rootLo rootHi
abbrev model : Set V := {x | InComplement inwardNormal x}
abbrev label (i : J) := i.val.1
abbrev ij (i : J) := i.val.2
def Y (i : J) : V := latticeSite inwardNormal (label i) (ij i)
def m (i : J) : V := normalFor inwardNormal (label i)

theorem a_pos : 0 < a := by unfold a; positivity
theorem a_le_one : a ≤ 1 := by unfold a; norm_num
theorem gamma_pos : 0 < γ := by unfold γ; positivity
theorem H_pos : 0 < H := by unfold H; positivity
theorem T_pos : 0 < T := by unfold T; positivity
theorem m_pos (i : J) : 0 < m i 2 := normalFor_pos inwardNormal inwardNormal_pos (label i)
theorem m_unit (i : J) : dot3 (m i) (m i) = 1 := by
  unfold m
  cases h : label i with
  | none => change dot3 e3 e3 = 1; norm_num [dot3,e3]
  | some k => exact inwardNormal_unit k

def S (i : J) : V ≃ᴬ[ℝ] V := templateAffine a a_pos (m i) (m_pos i) (Y i)
def W (w : List J) : V ≃ᴬ[ℝ] V := wordAffine S w
abbrev F : Set V := HardyIFS.attractor (fun i => S i) P
abbrev C : Set V := periodic T F

theorem S_similarity (i : J) (x y : V) :
    euclideanDist (S i x) (S i y) = a*euclideanDist x y :=
  templateAffine_similarity _ _ _ _ _ _ _

theorem W_similarity (w : List J) (x y : V) :
    euclideanDist (W w x) (W w y) = a^w.length*euclideanDist x y := by
  induction w with
  | nil => simp [W,wordAffine]
  | cons i w ih =>
    change euclideanDist (S i (W w x)) (S i (W w y)) = _
    rw [S_similarity,ih,List.length_cons,pow_succ]
    ring

theorem W_append (u v : List J) (x : V) : W (u++v) x = W u (W v x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change S i (W (u++v) x) = S i (W u (W v x))
    rw [ih]

theorem S_into (i : J) (x : V) (hx : x ∈ P) : S i x ∈ P ∧ S i x ∈ model := by
  have haM : 2*a ≤ clearance := by unfold a clearance; norm_num
  have ha3 : 2*a ≤ 3/5 := by unfold a; norm_num
  exact retained_prism_contained inwardNormal inwardNormal_unit inwardNormal_pos normalIndexZero
    inwardNormal_zero a_pos haM ha3 (label i) (Y i) x i.property.1 i.property.2.1 hx

theorem W_into (w : List J) (x : V) (hx : x ∈ P) : W w x ∈ P := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact (S_into i (W w x) ih).1

theorem W_into_model (w : List J) (hw : w ≠ []) (x : V) (hx : x ∈ P) :
    W w x ∈ model := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons i w => exact (S_into i (W w x) (W_into w x hx)).2

theorem zero_mem_P : (0:V) ∈ P := by
  apply mem_box.mpr
  intro j
  fin_cases j <;> norm_num [rootLo,rootHi]

/-- Every point horizontally outside the root square and vertically below
zero belongs to the complement of the local model. Four exact rim normals
from the actual dyadic cap grid suffice; no approximation is used. -/
theorem exterior_square_model {x : V} (hz : x 2 ≤ 0)
    (hx : 1 ≤ |x 0| ∨ 1 ≤ |x 1|) : x ∈ model := by
  have hgrid : ((2^25:ℤ):ℝ)*gridSpacing = 1/2 := by unfold gridSpacing; norm_num
  have hgrid' : (-33554432:ℝ)*gridSpacing = -(1/2) := by unfold gridSpacing; norm_num
  let iP : NormalIndices := ⟨(2^25,0),by rw [hgrid]; norm_num⟩
  let iN : NormalIndices := ⟨(-(2^25),0),by push_cast; rw [hgrid']; norm_num⟩
  let jP : NormalIndices := ⟨(0,2^25),by rw [hgrid]; norm_num⟩
  let jN : NormalIndices := ⟨(0,-(2^25)),by push_cast; rw [hgrid']; norm_num⟩
  have hp0 : eval (sphericalPlane (inwardNormal iP)) x = 4/3*x 0-16/15 := by
    unfold inwardNormal iP
    dsimp only
    simp only [Int.cast_zero]
    change eval (sphericalPlane (![ -HardySphereNormals.nx (((2^25:ℤ):ℝ)*gridSpacing) (0*gridSpacing),
      -HardySphereNormals.ny (((2^25:ℤ):ℝ)*gridSpacing) (0*gridSpacing),
      -HardySphereNormals.nz (((2^25:ℤ):ℝ)*gridSpacing) (0*gridSpacing)])) x = _
    rw [hgrid,zero_mul]
    norm_num [eval,sphericalPlane,HardySphereNormals.nx,HardySphereNormals.ny,HardySphereNormals.nz,HardySphereNormals.denom]
    ; ring
  have hn0 : eval (sphericalPlane (inwardNormal iN)) x = -(4/3)*x 0-16/15 := by
    unfold inwardNormal iN
    dsimp only
    simp only [Int.cast_zero]
    change eval (sphericalPlane (![ -HardySphereNormals.nx (((-(2^25):ℤ):ℝ)*gridSpacing) (0*gridSpacing),
      -HardySphereNormals.ny (((-(2^25):ℤ):ℝ)*gridSpacing) (0*gridSpacing),
      -HardySphereNormals.nz (((-(2^25):ℤ):ℝ)*gridSpacing) (0*gridSpacing)])) x = _
    push_cast
    rw [hgrid',zero_mul]
    norm_num [eval,sphericalPlane,HardySphereNormals.nx,HardySphereNormals.ny,HardySphereNormals.nz,HardySphereNormals.denom]
    ; ring
  have hp1 : eval (sphericalPlane (inwardNormal jP)) x = 4/3*x 1-16/15 := by
    unfold inwardNormal jP
    dsimp only
    simp only [Int.cast_zero]
    change eval (sphericalPlane (![ -HardySphereNormals.nx (0*gridSpacing) (((2^25:ℤ):ℝ)*gridSpacing),
      -HardySphereNormals.ny (0*gridSpacing) (((2^25:ℤ):ℝ)*gridSpacing),
      -HardySphereNormals.nz (0*gridSpacing) (((2^25:ℤ):ℝ)*gridSpacing)])) x = _
    rw [hgrid,zero_mul]
    norm_num [eval,sphericalPlane,HardySphereNormals.nx,HardySphereNormals.ny,HardySphereNormals.nz,HardySphereNormals.denom]
    ; ring
  have hn1 : eval (sphericalPlane (inwardNormal jN)) x = -(4/3)*x 1-16/15 := by
    unfold inwardNormal jN
    dsimp only
    simp only [Int.cast_zero]
    change eval (sphericalPlane (![ -HardySphereNormals.nx (0*gridSpacing) (((-(2^25):ℤ):ℝ)*gridSpacing),
      -HardySphereNormals.ny (0*gridSpacing) (((-(2^25):ℤ):ℝ)*gridSpacing),
      -HardySphereNormals.nz (0*gridSpacing) (((-(2^25):ℤ):ℝ)*gridSpacing)])) x = _
    push_cast
    rw [hgrid',zero_mul]
    norm_num [eval,sphericalPlane,HardySphereNormals.nx,HardySphereNormals.ny,HardySphereNormals.nz,HardySphereNormals.denom]
    ; ring
  refine ⟨hz,?_⟩
  rcases hx with h|h
  · rcases le_abs.mp h with h'|h'
    · exact ⟨iP,by rw [hp0]; linarith⟩
    · exact ⟨iN,by rw [hn0]; linarith⟩
  · rcases le_abs.mp h with h'|h'
    · exact ⟨jP,by rw [hp1]; linarith⟩
    · exact ⟨jN,by rw [hn1]; linarith⟩

theorem same_label_center_depth {i j : J} (hl : label i = label j) :
    dot3 (m i) (Y j-Y i) = 0 := by
  have hyi := i.property.1
  have hyj := j.property.1
  change OnFacet inwardNormal (label i) (Y i) at hyi
  change OnFacet inwardNormal (label j) (Y j) at hyj
  rw [← hl] at hyj
  cases h : label i with
  | none =>
    rw [h] at hyi hyj
    have hm : m i = e3 := by unfold m; rw [h]; rfl
    rw [hm]
    change 0*(Y j 0-Y i 0)+0*(Y j 1-Y i 1)+1*(Y j 2-Y i 2) = 0
    linarith [hyi.1,hyj.1]
  | some k =>
    rw [h] at hyi hyj
    have hm : m i = inwardNormal k := by unfold m; rw [h]; rfl
    rw [hm]
    have hnz := inwardNormal_pos k
    have h1 := hyi.1
    have h2 := hyj.1
    unfold eval sphericalPlane at h1 h2
    field_simp [hnz.ne'] at h1 h2
    unfold dot3
    simp only [Pi.sub_apply]
    nlinarith

theorem frame_third_eq_dot {n : V} (hn : dot3 n n = 1) (hnz : 0 < n 2) (x : V) :
    frame (n+e3) x 2 = dot3 n x := by
  have hh := inward_component hn hnz (frame (n+e3) x)
  rw [frame_involutive (inward_frame_nonzero hnz)] at hh
  exact hh.symm

/-- Sibling coordinates are an untranslated unit box plus the inverse-frame
center difference divided by lambda. Applies exactly to siblings on the
same facet, whose frames are equal by construction. -/
theorem same_label_inverse {i j : J} (hl : label i = label j) (x : V) :
    (S i).symm (S j x) = x + a⁻¹ • frame (m i+e3) (Y j-Y i) := by
  have hm : m i = m j := congrArg (normalFor inwardNormal) hl
  apply (S i).injective
  rw [(S i).apply_symm_apply]
  change Y j + a • frame (m j+e3) x =
    Y i + a • frame (m i+e3) (x+a⁻¹ • frame (m i+e3) (Y j-Y i))
  rw [← hm]
  rw [show frame (m i+e3) (x+a⁻¹ • frame (m i+e3) (Y j-Y i)) =
    frame (m i+e3) x + frame (m i+e3) (a⁻¹ • frame (m i+e3) (Y j-Y i)) from
    (frameLinear (m i+e3)).map_add _ _,
    show frame (m i+e3) (a⁻¹ • frame (m i+e3) (Y j-Y i)) =
      a⁻¹ • frame (m i+e3) (frame (m i+e3) (Y j-Y i)) from
    (frameLinear (m i+e3)).map_smul _ _,frame_involutive (inward_frame_nonzero (m_pos i))]
  simp only [smul_add,smul_smul,mul_inv_cancel₀ a_pos.ne',one_smul]
  abel

theorem same_label_tangent_gap {i j : J} (hne : i ≠ j) (hl : label i = label j) :
    ∃ k : Fin 3, (k=0 ∨ k=1) ∧
      2*(1+γ)*a ≤ |frame (m i+e3) (Y j-Y i) k| := by
  have hkne : ij i ≠ ij j := fun h => hne (Subtype.ext (Prod.ext hl h))
  obtain ⟨k,hk⟩ : ∃ k, ij i k ≠ ij j k := by
    by_contra! h
    exact hkne (funext h)
  let l := Fin.castLE (by decide : 2 ≤ 3) k
  have hl' : l=0 ∨ l=1 := by fin_cases k <;> decide
  refine ⟨l,hl',?_⟩
  have hYi := latticeSite_grid inwardNormal inwardNormal_pos (label i) (ij i) k
  have hYj := latticeSite_grid inwardNormal inwardNormal_pos (label j) (ij j) k
  rw [← hl] at hYj
  have hdiff : frame (m i+e3) (Y j-Y i) l = mesh*((ij j k-ij i k : ℤ):ℝ) := by
    rw [show frame (m i+e3) (Y j-Y i) =
      frame (m i+e3) (Y j)-frame (m i+e3) (Y i) from (frameLinear (m i+e3)).map_sub _ _]
    change frame (normalFor inwardNormal (label i)+e3) (latticeSite inwardNormal (label j) (ij j)) l -
      frame (normalFor inwardNormal (label i)+e3) (latticeSite inwardNormal (label i) (ij i)) l = _
    rw [← hl,Int.cast_sub,hYi,hYj]
    ring
  change mesh ≤ _
  rw [hdiff,abs_mul,abs_of_pos (by unfold mesh; positivity : 0 < mesh)]
  have hh : (1:ℝ) ≤ |((ij j k-ij i k : ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk.symm)
  have hmul := mul_le_mul_of_nonneg_left hh (by unfold mesh; positivity : 0 ≤ mesh)
  simpa only [mul_one] using hmul

/-- Nearby siblings of the same facet lie in the local model's exterior
after normalizing the current prism. They have depth <=0 and at least one
horizontal coordinate of magnitude >=1+2gamma. -/
theorem same_label_sibling_model {i j : J} (hne : i ≠ j) (hl : label i = label j)
    (x : V) (hx : x ∈ P) : (S i).symm (S j x) ∈ model := by
  rw [same_label_inverse hl]
  have hdepth := same_label_center_depth hl
  have hthird := frame_third_eq_dot (m_unit i) (m_pos i) (Y j-Y i)
  rw [hdepth] at hthird
  have hx2 := (root_coordinates x hx).2.2.2
  have hz : (x+a⁻¹ • frame (m i+e3) (Y j-Y i)) 2 ≤ 0 := by
    change x 2+a⁻¹*frame (m i+e3) (Y j-Y i) 2 ≤ 0
    rw [hthird,mul_zero,add_zero]
    exact hx2
  obtain ⟨k,hk,hgap⟩ := same_label_tangent_gap hne hl
  have hxk : |x k| ≤ 1 := by
    rcases hk with rfl|rfl
    · exact (root_coordinates x hx).1
    · exact (root_coordinates x hx).2.1
  have hscaled : 2*(1+γ) ≤ |a⁻¹*frame (m i+e3) (Y j-Y i) k| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr a_pos),← div_eq_inv_mul]
    exact (le_div_iff₀ a_pos).mpr hgap
  have htri := abs_sub (x k+a⁻¹*frame (m i+e3) (Y j-Y i) k) (x k)
  rw [add_sub_cancel_left] at htri
  have hh : 1 ≤ |(x+a⁻¹ • frame (m i+e3) (Y j-Y i)) k| := by
    change 1 ≤ |x k+a⁻¹*frame (m i+e3) (Y j-Y i) k|
    linarith [gamma_pos]
  exact exterior_square_model hz (by rcases hk with rfl|rfl; exact Or.inl hh; exact Or.inr hh)

/-- Exact first-level separation, with the much larger cross-facet gap
available separately. -/
theorem child_cross_gap {i j : J} (hl : label i ≠ label j) {x y : V}
    (hx : x ∈ P) (hy : y ∈ P) :
    (200*H-4)*a ≤ euclideanDist (S i x) (S j y) := by
  have hc := different_facet_centers_gap inwardNormal inwardNormal_unit inwardNormal_pos
    inwardNormal_injective hl i.property.1 j.property.1 i.property.2.1 j.property.2.1
  have hh := cross_prism_gap a_pos (m_pos i) (m_pos j) hc hx hy
  have hEq : 2*clearance-4*a = (200*H-4)*a := by unfold H clearance a; ring
  rw [hEq] at hh
  exact hh

theorem child_gap {i j : J} (hne : i ≠ j) {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    2*γ*a ≤ euclideanDist (S i x) (S j y) := by
  by_cases hl : label i = label j
  · have hm : m i = m j := congrArg (normalFor inwardNormal) hl
    have hgY : ∀ k : Fin 2, frame (m i+e3) (Y i) (Fin.castLE (by decide : 2 ≤ 3) k) =
        frame (m i+e3) (facetOrigin inwardNormal (label i)) (Fin.castLE (by decide : 2 ≤ 3) k) +
          2*(1+γ)*a*(ij i k : ℝ) := latticeSite_grid inwardNormal inwardNormal_pos (label i) (ij i)
    have hgZ : ∀ k : Fin 2, frame (m i+e3) (Y j) (Fin.castLE (by decide : 2 ≤ 3) k) =
        frame (m i+e3) (facetOrigin inwardNormal (label i)) (Fin.castLE (by decide : 2 ≤ 3) k) +
          2*(1+γ)*a*(ij j k : ℝ) := by
      intro k
      rw [hm,hl]
      exact latticeSite_grid inwardNormal inwardNormal_pos (label j) (ij j) k
    have hne' : ij i ≠ ij j := fun h => hne (Subtype.ext (Prod.ext hl h))
    have hh := same_facet_grid_gap a_pos gamma_pos.le (m_pos i) (ij i) (ij j) hne'
      (fun k => frame (m i+e3) (facetOrigin inwardNormal (label i)) (Fin.castLE (by decide : 2 ≤ 3) k))
      hgY hgZ hx hy
    change 2*γ*a ≤ euclideanDist (S i x) (S j y)
    unfold S
    simpa only [hm] using hh
  · have hh := child_cross_gap hl hx hy
    have hgH : 2*γ ≤ 200*H-4 := by unfold γ H; norm_num
    exact (mul_le_mul_of_nonneg_right hgH a_pos.le).trans hh

/-- Unequal equal-length words split at a first differing child. -/
theorem first_divergence (w v : List J) (hlen : w.length = v.length) (hne : w ≠ v) :
    ∃ (p u t : List J) (i j : J),
      w = p++i::u ∧ v = p++j::t ∧ i ≠ j ∧ u.length = t.length := by
  induction w generalizing v with
  | nil => have hv : v=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
           exact (hne hv.symm).elim
  | cons i w ih =>
    cases v with
    | nil => simp at hlen
    | cons j v =>
      have hlen' : w.length = v.length := by simpa using hlen
      by_cases h : i = j
      · subst j
        have hne' : w ≠ v := fun h => hne (congrArg (List.cons i) h)
        obtain ⟨p,u,t,i',j',hw,hv,hh,ht⟩ := ih v hlen' hne'
        exact ⟨i::p,u,t,i',j',congrArg (List.cons i) hw,congrArg (List.cons i) hv,hh,ht⟩
      · exact ⟨[],w,v,i,j,rfl,rfl,h,hlen'⟩

/-- After normalization by w, all unequal same-generation prisms either
belong to the local model exterior (last child on same facet), or are
far from zero. Earlier ancestor siblings have gap >= 2 gamma/lambda. -/
theorem normalized_word_classification (w v : List J) (hlen : w.length = v.length)
    (hne : w ≠ v) (x : V) (hx : x ∈ P) :
    (W w).symm (W v x) ∈ model ∨
    (200*H-4 ≤ euclideanDist ((W w).symm (W v x)) 0 ∨
      2*γ/a ≤ euclideanDist ((W w).symm (W v x)) 0) := by
  obtain ⟨p,u,t,i,j,hw,hv,hij,ht⟩ := first_divergence w v hlen hne
  rw [hw,hv]
  let X := (W (p++i::u)).symm (W (p++j::t) x)
  have he : W (p++i::u) X = W (p++j::t) x := (W _).apply_symm_apply _
  by_cases hu : u=[]
  · subst u
    have ht' : t=[] := List.length_eq_zero_iff.mp (by simpa using ht.symm)
    subst t
    have he' : (S i).symm (S j x) = X := by
      apply (S i).injective
      rw [(S i).apply_symm_apply]
      apply (W p).injective
      rw [W_append,W_append] at he
      exact he.symm
    change X ∈ model ∨ (200*H-4 ≤ euclideanDist X 0 ∨ 2*γ/a ≤ euclideanDist X 0)
    by_cases hl : label i = label j
    · exact Or.inl (he' ▸ same_label_sibling_model hij hl x hx)
    · have hgap := child_cross_gap hl zero_mem_P hx
      have hEq : S i X = S j x := by rw [← he',(S i).apply_symm_apply]
      rw [← hEq,S_similarity,euclidean_symm 0 X] at hgap
      exact Or.inr (Or.inl (le_of_mul_le_mul_left (by nlinarith [hgap]) a_pos))
  · have huLen : 1 ≤ u.length := List.length_pos_iff.mpr hu
    have hgap := child_gap hij (W_into u 0 zero_mem_P) (W_into t x hx)
    have hscale : a^(p.length + 1 + u.length)*euclideanDist X 0 =
        a^p.length * euclideanDist (S j (W t x)) (S i (W u 0)) := by
      calc
        _ = euclideanDist (W (p++i::u) X) (W (p++i::u) 0) := by
          rw [W_similarity,List.length_append,List.length_cons]
          ring_nf
        _ = _ := by
          rw [he,W_append,W_append]
          change euclideanDist (W p (S j (W t x))) (W p (S i (W u 0))) = _
          rw [W_similarity]
    rw [euclidean_symm] at hgap
    have h1 : a^p.length*(2*γ*a) ≤ a^(p.length+1+u.length)*euclideanDist X 0 := by
      rw [hscale]
      exact mul_le_mul_of_nonneg_left hgap (pow_nonneg a_pos.le _)
    rw [pow_add,pow_add,pow_one] at h1
    have h2 : 2*γ ≤ a^u.length*euclideanDist X 0 := by
      nlinarith [le_of_mul_le_mul_left (show (a^p.length*a)*(2*γ) ≤
        (a^p.length*a)*(a^u.length*euclideanDist X 0) by nlinarith [h1]) (mul_pos (pow_pos a_pos _) a_pos)]
    have hapow : a^u.length ≤ a := by
      simpa using pow_le_pow_of_le_one a_pos.le a_le_one huLen
    have hh : 2*γ ≤ a*euclideanDist X 0 := h2.trans (mul_le_mul_of_nonneg_right hapow (euclidean_nonneg _ _))
    exact Or.inr (Or.inr ((div_le_iff₀ a_pos).mpr (by simpa [mul_comm] using hh)))

theorem F_subset_P : F ⊆ P := HardyIFS.attractor_subset_root (fun i => S i) P

theorem F_subset_model : F ⊆ model := by
  intro x hx
  have hh : x ∈ HardyIFS.level (fun i => S i) P 1 := mem_iInter.mp hx 1
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hh
  exact (S_into i u hu).2

theorem sites_finite : Finite J := by
  let _ : Finite NormalIndices := normalIndices_finite
  exact retained_sites_finite inwardNormal inwardNormal_unit inwardNormal_pos normalIndexZero inwardNormal_zero

theorem F_nonempty (hne : Nonempty J) : F.Nonempty := by
  let _ : Finite J := sites_finite
  let _ : Nonempty J := hne
  exact HardyIFS.attractor_nonempty (fun i => S i) P (fun i => (S i).continuous)
    (isCompact_univ_pi (fun _ => isCompact_Icc)) ⟨0,zero_mem_P⟩
    (fun i x hx => (S_into i x hx).1)

theorem F_word_image_subset (w : List J) : W w '' F ⊆ F := by
  unfold W
  rw [← prism_eq_affine_image S]
  exact HardyIFS.prism_attractor_subset (fun i => S i) P (fun i x hx => (S_into i x hx).1) w

theorem F_word_cover (n : ℕ) {x : V} (hx : x ∈ F) :
    ∃ (w : List J) (u : V), w.length = n ∧ u ∈ F ∧ W w u = x := by
  let _ : Finite J := sites_finite
  let _ : Fintype J := Fintype.ofFinite _
  have hmap : ∀ i, MapsTo (S i) P P := fun i x hx => (S_into i x hx).1
  have hinv := HardyIFS.attractor_invariant (fun i => S i) P hmap (fun i => (S i).injective)
  have he : ∀ m : ℕ, HardyIFS.level (fun i => S i) F m = F := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => change HardyIFS.step (fun i => S i) (HardyIFS.level (fun i => S i) F m) = F
                   rw [ih,← hinv]
  have hl : x ∈ HardyIFS.level (fun i => S i) F n := (he n).symm ▸ hx
  obtain ⟨w,hw,hxw⟩ := (HardyIFS.mem_level_iff (fun i => S i) F n x).mp hl
  rw [prism_eq_affine_image S] at hxw
  obtain ⟨u,hu,heq⟩ := hxw
  exact ⟨w,u,hw,hu,heq⟩

/-- Global word placement in a specific period, still an exact Euclidean similarity. -/
def G (z : Z) (w : List J) : V ≃ᴬ[ℝ] V :=
  (W w).trans (ContinuousAffineEquiv.constVAdd ℝ V (center T z))

theorem G_apply (z : Z) (w : List J) (x : V) :
    G z w x = center T z + W w x := rfl

theorem euclidean_translate (c x y : V) :
    euclideanDist (c+x) (c+y) = euclideanDist x y := by
  unfold euclideanDist
  simp only [Pi.add_apply,add_sub_add_left_eq_sub]

theorem G_similarity (z : Z) (w : List J) (x y : V) :
    euclideanDist (G z w x) (G z w y) = a^w.length*euclideanDist x y := by
  rw [G_apply,G_apply,euclidean_translate,W_similarity]

theorem G_inverse_same_period (z : Z) (w : List J) (x : V) :
    (G z w).symm (center T z+x) = (W w).symm x := by
  apply (G z w).injective
  rw [(G z w).apply_symm_apply,G_apply,(W w).apply_symm_apply]

/-- Every point of the actual periodic complement, normalized to a chosen
word prism, is either in the local model complement or at one of three
explicit large exclusion distances from the origin. -/
theorem normalized_global_classification (z : Z) (w : List J) {y : V} (hy : y ∈ C) :
    let x := (G z w).symm y
    x ∈ model ∨ (200*H-4 ≤ euclideanDist x 0 ∨
      2*γ/a ≤ euclideanDist x 0 ∨ T-4 ≤ euclideanDist x 0) := by
  obtain ⟨z',f,hf,rfl⟩ := mem_iUnion.mp hy
  by_cases hz : z = z'
  · subst z'
    rw [G_inverse_same_period]
    obtain ⟨v,u,hv,hu,he⟩ := F_word_cover w.length hf
    by_cases hw : w=v
    · subst v
      rw [← he,(W w).symm_apply_apply]
      exact Or.inl (F_subset_model hu)
    · rw [← he]
      rcases normalized_word_classification w v hv.symm hw u (F_subset_P hu) with hh|hh
      · exact Or.inl hh
      · rcases hh with hh|hh
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr (Or.inl hh))
  · let x := (G z w).symm (center T z'+f)
    have hG : G z w x = center T z'+f := (G _ _).apply_symm_apply _
    have hperiod : T ≤ euclideanDist (center T z) (center T z') :=
      (centers_separated T_pos hz).trans (euclideanDist_sup_comparison _ _).1
    have hroot1 : euclideanDist (G z w 0) (center T z) ≤ 2 := by
      rw [G_apply]
      have hzero : (center T z : V)=center T z+0 := by simp
      calc
        _ = euclideanDist (center T z+W w 0) (center T z+0) := congrArg _ hzero
        _ = euclideanDist (W w 0) 0 := euclidean_translate _ _ _
        _ ≤ _ := root_euclidean_radius _ (W_into w 0 zero_mem_P)
    have hroot2 : euclideanDist (center T z'+f) (center T z') ≤ 2 := by
      have hh := root_euclidean_radius f (F_subset_P hf)
      calc
        _ = euclideanDist (center T z'+f) (center T z'+0) := by simp
        _ = euclideanDist f 0 := euclidean_translate _ _ _
        _ ≤ _ := hh
    have htri := euclidean_triangle (center T z) (G z w 0) (center T z')
    rw [euclidean_symm (center T z) (G z w 0)] at htri
    have htri' := euclidean_triangle (G z w 0) (G z w x) (center T z')
    rw [hG] at htri'
    rw [← hG,G_similarity,euclidean_symm 0 x] at htri'
    rw [hG] at htri'
    have hnear : T-4 ≤ a^w.length*euclideanDist x 0 := by linarith
    have hfac : a^w.length ≤ 1 := pow_le_one₀ a_pos.le a_le_one
    have hmul := mul_le_mul_of_nonneg_right hfac (euclidean_nonneg x 0)
    exact Or.inr (Or.inr (Or.inr (hnear.trans (by simpa using hmul))))

/-- The actual Euclidean lift of a coordinate subset and its distance. -/
def lift (A : Set V) : Set (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 '' A

def dE (x : V) (A : Set V) : ℝ := infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (lift A)

theorem dE_le_dist {x y : V} {A : Set V} (hy : y ∈ A) :
    dE x A ≤ euclideanDist x y := by
  rw [euclideanDist_eq_PiL2]
  exact infDist_le_dist_of_mem (mem_image_of_mem _ hy)

theorem dE_lower {x : V} {A : Set V} {b : ℝ} (hA : A.Nonempty)
    (hb : ∀ y ∈ A, b ≤ euclideanDist x y) : b ≤ dE x A := by
  apply (le_infDist (hA.image _)).mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [← euclideanDist_eq_PiL2]
  exact hb y hy

def b : V := ![0,0,-1]

theorem b_mem_model : b ∈ model := by
  refine ⟨by norm_num [b],normalIndexZero,?_⟩
  rw [inwardNormal_zero,spherePlane_e3]
  norm_num [b]

theorem b_norm : euclideanDist b 0 = 1 := by
  unfold euclideanDist
  rw [Fin.sum_univ_three]
  norm_num [b]

theorem model_nonempty : model.Nonempty := ⟨b,b_mem_model⟩

theorem C_nonempty (hne : Nonempty J) : C.Nonempty := periodic_nonempty (F_nonempty hne)

theorem model_clearance_upper {x : V} (hx : euclideanDist x 0 ≤ H+2) :
    dE x model ≤ H+3 := by
  have htri := euclidean_triangle x 0 b
  rw [euclidean_symm 0 b,b_norm] at htri
  exact (dE_le_dist b_mem_model).trans (by linarith)

theorem remote_thresholds :
    2*H+5 ≤ 200*H-4 ∧ 2*H+5 ≤ 2*γ/a ∧ 2*H+5 ≤ T-4 := by
  constructor
  · unfold H; norm_num
  constructor
  · apply (le_div_iff₀ a_pos).mpr
    have haEq : a=(2:ℝ)^(-256:ℤ) := rfl
    have hγEq : γ=(2:ℝ)^(-20:ℤ) := rfl
    unfold H
    rw [haEq,hγEq]
    norm_num
  · unfold H T; norm_num

/-- Every local path point with Euclidean radius at most H+2 retains its
full modeled clearance under all IFS iterations and period placements.
The actual distance is scaled by lambda^word.length. -/
theorem global_clearance_ge_model (hne : Nonempty J) (z : Z) (w : List J)
    (x : V) (hx : euclideanDist x 0 ≤ H+2) :
    a^w.length*dE x model ≤ dE (G z w x) C := by
  apply dE_lower (C_nonempty hne)
  intro y hy
  let u := (G z w).symm y
  have he : G z w u = y := (G _ _).apply_symm_apply _
  rw [← he,G_similarity]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a_pos.le _)
  rcases normalized_global_classification z w hy with hmodel|hremote
  · exact dE_le_dist hmodel
  · have hfar : 2*H+5 ≤ euclideanDist u 0 := by
      rcases hremote with h|h|h
      · exact remote_thresholds.1.trans h
      · exact remote_thresholds.2.1.trans h
      · exact remote_thresholds.2.2.trans h
    have htri := euclidean_triangle u x 0
    rw [euclidean_symm u x] at htri
    have hm := model_clearance_upper hx
    linarith

theorem o_norm : euclideanDist o 0 = H := by
  unfold euclideanDist
  rw [Fin.sum_univ_three]
  change Real.sqrt (((0:ℝ)-0)^2+(0-0)^2+(H-0)^2) = H
  simp only [sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq H_pos.le]

theorem o_model_clearance : H ≤ dE o model := by
  apply dE_lower model_nonempty
  intro y hy
  have hz : y 2 ≤ 0 := hy.1
  have hcoord := euclidean_coord o y 2
  change |H-y 2| ≤ euclideanDist o y at hcoord
  rw [abs_of_nonneg (by linarith [H_pos] : 0 ≤ H-y 2)] at hcoord
  linarith [H_pos]

/-- Every actual word-anchor has the claimed precise lower and upper
clearance scale (the upper H+2 improves H+3). -/
theorem actual_anchor_clearance (hne : Nonempty J) (z : Z) (w : List J) :
    H*a^w.length ≤ dE (G z w o) C ∧
      dE (G z w o) C ≤ (H+3)*a^w.length := by
  constructor
  · have hh := global_clearance_ge_model hne z w o (by rw [o_norm]; linarith)
    have hmul := mul_le_mul_of_nonneg_left o_model_clearance (pow_nonneg a_pos.le w.length)
    exact (show H*a^w.length ≤ a^w.length*dE o model by nlinarith [hmul]).trans hh
  · obtain ⟨f,hf⟩ := F_nonempty hne
    have hf' : G z w f ∈ C := by
      apply mem_iUnion.mpr
      refine ⟨z,W w f,?_,rfl⟩
      exact F_word_image_subset w (mem_image_of_mem _ hf)
    have hh := dE_le_dist (x := G z w o) hf'
    rw [G_similarity] at hh
    have htri := euclidean_triangle o 0 f
    rw [o_norm,euclidean_symm 0 f] at htri
    have hfR := root_euclidean_radius f (F_subset_P hf)
    have hd : euclideanDist o f ≤ H+3 := by linarith
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hd (pow_nonneg a_pos.le w.length)])

/-- The coordinate-set lift agrees with the inverse-image definition used
by the Euclidean path integrals. -/
theorem lift_eq_preimage (A : Set V) :
    lift A = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → V) ⁻¹' A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨WithLp.ofLp x,hx,WithLp.toLp_ofLp 2 x⟩

theorem lift_model_eq :
    lift model = {x : EuclideanSpace ℝ (Fin 3) | InComplement inwardNormal (WithLp.ofLp x)} :=
  lift_eq_preimage model

theorem G_child (z : Z) (w : List J) (i : J) (x : V) :
    G z (w++[i]) x = G z w (S i x) := by
  rw [G_apply,G_apply,W_append]
  rfl

/-- Global clearance comparison directly in the actual Euclidean space:
the exterior of the lifted complement contains every lifted model path
point of positive modeled clearance in the radius H+2. -/
theorem lifted_global_clearance_ge_model (hne : Nonempty J) (z : Z) (w : List J)
    (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ H+2) :
    a^w.length * infDist x {y : EuclideanSpace ℝ (Fin 3) |
      InComplement inwardNormal (WithLp.ofLp y)} ≤
      infDist (WithLp.toLp 2 (G z w (WithLp.ofLp x)) : EuclideanSpace ℝ (Fin 3)) (lift C) := by
  have hx' : euclideanDist (WithLp.ofLp x) 0 ≤ H+2 := by
    rw [euclideanDist_eq_PiL2,WithLp.toLp_ofLp]
    change dist x 0 ≤ H+2
    simpa [dist_zero_right] using hx
  have hh := global_clearance_ge_model hne z w (WithLp.ofLp x) hx'
  unfold dE at hh
  rwa [WithLp.toLp_ofLp,lift_model_eq] at hh

theorem lift_model_positive_survives (hne : Nonempty J) (z : Z) (w : List J)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ H+2)
    (hpos : 0 < infDist x (lift model)) :
    (WithLp.toLp 2 (G z w (WithLp.ofLp x)) : EuclideanSpace ℝ (Fin 3)) ∈ (lift C)ᶜ := by
  have hh := lifted_global_clearance_ge_model hne z w x hx
  rw [← lift_model_eq] at hh
  have hp := mul_pos (pow_pos a_pos w.length) hpos
  intro hmem
  rw [infDist_zero_of_mem hmem] at hh
  linarith

#print axioms lift_eq_preimage
#print axioms lift_model_eq
#print axioms G_child
#print axioms lifted_global_clearance_ge_model
#print axioms lift_model_positive_survives
#print axioms F_subset_model
#print axioms F_word_cover
#print axioms normalized_global_classification
#print axioms global_clearance_ge_model
#print axioms actual_anchor_clearance
#print axioms child_cross_gap
#print axioms child_gap
#print axioms first_divergence
#print axioms normalized_word_classification
#print axioms W_similarity
#print axioms W_append
#print axioms S_into
#print axioms exterior_square_model
#print axioms same_label_center_depth
#print axioms same_label_inverse
#print axioms same_label_tangent_gap
#print axioms same_label_sibling_model
end
end HardyAnchorGeometry

end AvkhadievHardyProblem8
