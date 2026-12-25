module

public import problems.radnaasumberel_weighted_hull_areas.lean.HullConvex
public import problems.radnaasumberel_weighted_hull_areas.lean.GeneralReduction

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set Finset MeasureTheory
open scoped BigOperators
namespace Radnaasumberel

/-- Adding one point to a fixed finite set: the area of its convex hull is
    a convex function of that additional point everywhere in the plane. -/
theorem hullArea_insert_convex {S:Set P} (hS:S.Finite) :
    ConvexOn ℝ univ (fun p:P=>hullArea (insert p S)) := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb hab
  by_cases hpq:p=q
  · subst q
    change hullArea (insert (a • p+b • p) S)≤a*hullArea (insert p S)+b*hullArea (insert p S)
    rw [←add_smul,hab,one_smul,←add_mul,hab,one_mul]
  · let c:P:=p+(-(q.2-p.2),q.1-p.1)
    have hc:orient p q c=sqNorm (q-p) := by simp [c,orient,det,sqNorm];ring
    have hpos:0<orient p q c:=hc.symm ▸ sqNorm_pos (sub_ne_zero.mpr (Ne.symm hpq))
    let F:=affineCols p q c
    let G:=coords p q c
    let T:=G '' S
    have hT:T.Finite:=hS.image G
    have hfF:F '' T=S:=by
      show F '' (G '' S)=S
      rw [Set.image_image]
      have he:(fun x=>F (G x))=id:=by funext x;exact coords_reproduce hpos.ne' x
      rw [he,image_id]
    have h0:F (B 0)=p:=by simpa [B] using affineCols0 p q c
    have h1:F A=q:=affineCols1 p q c
    have hmid:F (a • B 0+b • A)=a • p+b • q := by
      rw [Convex.combo_affine_apply hab,h0,h1]
    have hIm0:F '' insert (B 0) T=insert p S:=by rw [image_insert_eq,hfF,h0]
    have hIm1:F '' insert A T=insert q S:=by rw [image_insert_eq,hfF,h1]
    have hImm:F '' insert (a • B 0+b • A) T=insert (a • p+b • q) S:=by rw [image_insert_eq,hfF,hmid]
    have H:=hullArea_horiz hT (p:=B 0) (q:=A) (by simp [B,A]) ha hb hab
    change hullArea (insert (a • p+b • q) S)≤a*hullArea (insert p S)+b*hullArea (insert q S)
    rw [←hImm,←hIm0,←hIm1,hullArea_affine,hullArea_affine,hullArea_affine]
    have HH:=mul_le_mul_of_nonneg_left H (abs_nonneg (orient p q c))
    nlinarith only [HH]

variable {ι:Type*} [Fintype ι]

omit [Fintype ι] in
lemma subset_move_image {p:ι→P} {b:P} (J:Finset ι) (h:b∈p '' (↑J:Set ι)) (z:P) :
    (move p b z) '' (↑J:Set ι)=insert z ((p '' (↑J:Set ι))\{b}) := by
  classical
  ext x;constructor
  · rintro ⟨i,hi,he⟩
    by_cases hpi:p i=b
    · left;simpa [move,hpi] using he.symm
    · right
      have hh:p i=x:=by simpa [move,hpi] using he
      exact ⟨⟨i,hi,hh⟩,by simpa [←hh] using hpi⟩
  · rintro (rfl|⟨⟨i,hi,he⟩,hne⟩)
    · obtain ⟨i,hi,he⟩:=h
      exact ⟨i,hi,by simp [move,he]⟩
    · have hpi:p i≠b:=by simpa [←he] using hne
      exact ⟨i,hi,by rw [show move p b z i=p i by simp [move,hpi],he]⟩

omit [Fintype ι] in
lemma subset_move_image_none {p:ι→P} {b:P} (J:Finset ι) (h:b∉p '' (↑J:Set ι)) (z:P) :
    (move p b z) '' (↑J:Set ι)=p '' (↑J:Set ι) := by
  classical
  ext x;constructor
  · rintro ⟨i,hi,he⟩
    have hpi:p i≠b:=fun H=>h ⟨i,hi,H⟩
    exact ⟨i,hi,by simpa [move,hpi] using he⟩
  · rintro ⟨i,hi,he⟩
    have hpi:p i≠b:=fun H=>h ⟨i,hi,H⟩
    exact ⟨i,hi,by rw [show move p b z i=p i by simp [move,hpi],he]⟩

omit [Fintype ι] in
lemma hullArea_subset_move_convex (p:ι→P) (b:P) (J:Finset ι) :
    ConvexOn ℝ univ (fun z=>hullArea ((move p b z) '' (↑J:Set ι))) := by
  classical
  by_cases h:b∈p '' (↑J:Set ι)
  · have he:(fun z=>hullArea ((move p b z) '' (↑J:Set ι)))=
        fun z=>hullArea (insert z ((p '' (↑J:Set ι))\{b})):=by
      funext z;rw [subset_move_image J h z]
    rw [he]
    exact hullArea_insert_convex (J.finite_toSet.image p |>.sdiff)
  · have he:(fun z=>hullArea ((move p b z) '' (↑J:Set ι)))=
        fun _=>hullArea (p '' (↑J:Set ι)):=by
      funext z;rw [subset_move_image_none J h z]
    rw [he]
    exact convexOn_const _ convex_univ

/-- Sum of the areas of all k-label convex hulls, with no restriction on
    k (in particular the empty hull and hulls of one or two points have area zero). -/
def kAreaSum [DecidableEq ι] (k:ℕ) (p:ι→P) : ℝ :=
  ∑ J∈(Finset.univ:Finset ι).powersetCard k,hullArea (p '' (↑J:Set ι))

lemma kAreaSum_move_convex [DecidableEq ι] (k:ℕ) (p:ι→P) (b:P) :
    ConvexOn ℝ univ (fun z=>kAreaSum k (move p b z)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a c ha hc hac
  unfold kAreaSum
  rw [smul_eq_mul,smul_eq_mul,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun J _=>(hullArea_subset_move_convex p b J).2 hx hy ha hc hac)

theorem kAreaSum_reduce [DecidableEq ι] (k:ℕ) (p:ι→P) :
    ∃ q:ι→P, (support q).card≤3 ∧ labelHull q=labelHull p ∧ kAreaSum k p≤kAreaSum k q :=
  convex_relocation_reduce_to_three (kAreaSum k) (fun p b=>kAreaSum_move_convex k p b) p

#print axioms hullArea_insert_convex
#print axioms kAreaSum_reduce
end Radnaasumberel
