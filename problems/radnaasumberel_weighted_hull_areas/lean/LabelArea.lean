module

public import problems.radnaasumberel_weighted_hull_areas.lean.TriangleArea
public import problems.radnaasumberel_weighted_hull_areas.lean.Balance
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section


noncomputable section
set_option maxHeartbeats 1000000
open Set Finset
open scoped BigOperators
namespace Radnaasumberel

variable {ι : Type*} [Fintype ι]

/-- The finite support of a labelled family; labels may coincide. -/
def support (p : ι→P) : Finset P := by classical exact Finset.univ.image p

lemma mem_support (p:ι→P) (z:P) : z∈support p ↔ ∃ i,p i=z := by
  classical
  simp [support]

lemma support_image (p:ι→P) : (↑(support p):Set P)=Set.range p := by
  ext z
  exact mem_support p z

/-- Move every label situated at b to the new point z. -/
def move (p:ι→P) (b z:P) : ι→P := by classical exact fun i=>if p i=b then z else p i

omit [Fintype ι] in
lemma move_same (p:ι→P) (b:P) : move p b b=p := by
  classical
  funext i
  by_cases h:p i=b <;> simp [move,h]

lemma support_move (p:ι→P) {b z:P} (hb:b∈support p) :
    support (move p b z)=insert z ((support p).erase b) := by
  classical
  ext x
  rw [mem_support,Finset.mem_insert,Finset.mem_erase,mem_support]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h:p i=b
    · left; simpa [move,h] using hi.symm
    · right; have hh:p i=x:=by simpa [move,h] using hi
      exact ⟨by rwa [← hh],i,hh⟩
  · rintro (rfl|⟨hx,i,hi⟩)
    · obtain ⟨i,hi⟩ := (mem_support p b).mp hb
      exact ⟨i,by simp [move,hi]⟩
    · exact ⟨i,by simp [move,hi,hx]⟩

/-- Ordered triples are convenient with duplicate labels: repeated indices have zero area. -/
def orderedArea (p:ι→P) : ℝ := ∑ i,∑ j,∑ k,triArea (p i) (p j) (p k)

def totalArea (p:ι→P) : ℝ := orderedArea p / 6

def labelHull (p:ι→P) : ℝ := hullArea (↑(support p):Set P)

lemma labelHull_nonneg (p:ι→P) : 0≤labelHull p := by
  unfold labelHull hullArea MeasureTheory.Measure.real
  positivity

lemma triangle_convex_middle (a c:P) : ConvexOn ℝ univ (fun b=>triArea a b c) := by
  convert triangle_convex a c using 1
  ext b; exact triArea_swap12 a b c

lemma triangle_convex_last (a b:P) : ConvexOn ℝ univ (fun c=>triArea a b c) := by
  convert triangle_convex a b using 1
  ext c
  rw [triArea_swap23 a b c,triArea_swap12 a c b]

omit [Fintype ι] in
lemma triangle_move_convex (p:ι→P) (b:P) (i j k:ι) :
    ConvexOn ℝ univ (fun z=>triArea (move p b z i) (move p b z j) (move p b z k)) := by
  classical
  by_cases hi:p i=b
  · by_cases hj:p j=b
    · simpa only [move,hi,hj,ite_true,triArea_zero_left] using (convexOn_const (c:=(0:ℝ)) (convex_univ : Convex ℝ (univ:Set P)))
    · by_cases hk:p k=b
      · simpa only [move,hi,hj,hk,ite_true,ite_false,triArea_zero_outer] using (convexOn_const (c:=(0:ℝ)) (convex_univ : Convex ℝ (univ:Set P)))
      · simpa only [move,hi,hj,hk,ite_true,ite_false] using (triangle_convex (p j) (p k))
  · by_cases hj:p j=b
    · by_cases hk:p k=b
      · simpa only [move,hi,hj,hk,ite_true,ite_false,triArea_zero_right] using (convexOn_const (c:=(0:ℝ)) (convex_univ : Convex ℝ (univ:Set P)))
      · simpa only [move,hi,hj,hk,ite_true,ite_false] using (triangle_convex_middle (p i) (p k))
    · by_cases hk:p k=b
      · simpa only [move,hi,hj,hk,ite_true,ite_false] using (triangle_convex_last (p i) (p j))
      · simpa only [move,hi,hj,hk,ite_true,ite_false] using (convexOn_const (c:=triArea (p i) (p j) (p k)) (convex_univ : Convex ℝ (univ:Set P)))

/-- Moving all coincident labels is convex, not merely moving one label. -/
theorem orderedArea_move_convex (p:ι→P) (b:P) : ConvexOn ℝ univ (fun z=>orderedArea (move p b z)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy s t hs ht hst
  unfold orderedArea
  calc
    (∑ i, ∑ j, ∑ k, triArea (move p b (s • x + t • y) i) (move p b (s • x + t • y) j)
      (move p b (s • x + t • y) k)) ≤
      ∑ i, ∑ j, ∑ k, (s*triArea (move p b x i) (move p b x j) (move p b x k) +
        t*triArea (move p b y i) (move p b y j) (move p b y k)) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro k _
          exact (triangle_move_convex p b i j k).2 hx hy hs ht hst
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum,smul_eq_mul]

lemma hull_erase_redundant (S:Finset P) {b:P}
    (hb : b∈convexHull ℝ (↑(S.erase b):Set P)) :
    convexHull ℝ (↑(S.erase b):Set P)=convexHull ℝ (↑S:Set P) := by
  classical
  apply le_antisymm (convexHull_mono (by intro x hx; exact Finset.erase_subset b S hx))
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro x hx
  by_cases he:x=b
  · simpa [he] using hb
  · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨he,hx⟩)

/-- A redundant support point can be moved to one of the existing points with no loss
    of the convex objective or hull area, while strictly shrinking the support. -/
theorem collapse_redundant (p:ι→P) {b:P} (hb:b∈support p)
    (hc:b∈convexHull ℝ (↑((support p).erase b):Set P)) :
    ∃ q:ι→P, (support q).card<(support p).card ∧
      labelHull q=labelHull p ∧ orderedArea p≤orderedArea q := by
  classical
  let S:Finset P := (support p).erase b
  have hS:S.Nonempty := by
    by_contra! h
    have he:S=∅ := h
    rw [show (support p).erase b=S from rfl,he,Finset.coe_empty,convexHull_empty] at hc
    exact hc
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image S (fun z=>orderedArea (move p b z)) hS
  let q := move p b z
  have hq:support q=S := by
    unfold q; rw [support_move p hb,show (support p).erase b=S from rfl,Finset.insert_eq_of_mem hz]
  have he: labelHull q=labelHull p := by
    unfold labelHull hullArea
    rw [hq,show S=(support p).erase b from rfl,hull_erase_redundant _ hc]
  have hc' : (support q).card < (support p).card := by
    rw [hq,show S=(support p).erase b from rfl]
    exact Finset.card_erase_lt_of_mem hb
  have hsub : (↑S:Set P) ⊆ {x∈(univ:Set P) | orderedArea (move p b x)≤orderedArea q} := by
    intro x hx; exact ⟨mem_univ _,hmax x hx⟩
  have hconv := (orderedArea_move_convex p b).convex_le (orderedArea q)
  have H := convexHull_min hsub hconv hc
  have H' : orderedArea (move p b b)≤orderedArea q := H.2
  rw [move_same] at H'
  exact ⟨q,hc',he,H'⟩

#print axioms orderedArea_move_convex
#print axioms collapse_redundant
end Radnaasumberel
