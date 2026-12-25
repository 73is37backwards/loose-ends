module

public import problems.radnaasumberel_weighted_hull_areas.lean.SubsetApprox
public import problems.radnaasumberel_weighted_hull_areas.lean.WeightedArea

@[expose] public section


noncomputable section
set_option maxHeartbeats 800000
open Set Finset Filter
open scoped BigOperators Topology
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]
local instance weightedSubsetsLabelDecEq : DecidableEq ι := Classical.decEq ι

/-- Nonnegative weights on any finite collection of subsets of labels, allowing
    different subset cardinalities. -/
def weightedSubsets (collection:Finset (Finset ι)) (w:Finset ι→ℝ) (p:ι→P) : ℝ :=
    ∑ S ∈ collection,w S * hullArea (p '' (↑S:Set ι))

/-- The weight of subsets meeting every color of a three-coloring. -/
def hitWeight (collection:Finset (Finset ι)) (w:Finset ι→ℝ) (r:ι→Fin 3) : ℝ :=
    ∑ S ∈ collection,if (S.image r).card=3 then w S else 0

omit [Fintype ι] in
theorem weightedSubsets_move_convex (collection:Finset (Finset ι)) (w:Finset ι→ℝ) (hw:∀S,0≤w S)
    (p:ι→P) (b:P) : ConvexOn ℝ univ (fun z=>weightedSubsets collection w (move p b z)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a c ha hc hac
  unfold weightedSubsets
  calc
    _ ≤ ∑ J ∈ collection,w J*(a*hullArea (move p b x '' (↑J:Set ι))+c*hullArea (move p b y '' (↑J:Set ι))) := by
      exact Finset.sum_le_sum (fun J _=>mul_le_mul_of_nonneg_left ((hullArea_subset_move_convex p b J).2 hx hy ha hc hac) (hw J))
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,smul_eq_mul,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

omit [Fintype ι] in
lemma color_image_card (p:ι→P) (r:ι→Fin 3) (hr:∀i j,r i=r j ↔ p i=p j) (J:Finset ι) :
    (J.image r).card=(J.image p).card := by
  classical
  let col (x:P):Fin 3:=if h:∃i,p i=x then r (Classical.choose h) else 0
  have hc (i:ι):col (p i)=r i:=by
    unfold col
    have hi:∃j,p j=p i:=⟨i,rfl⟩
    rw [dite_eq_left hi]
    exact (hr _ _).mpr (Classical.choose_spec hi)
  have he:J.image r=(J.image p).image col:=by
    rw [Finset.image_image]
    congr 1
    funext i;exact (hc i).symm
  rw [he]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
  rw [hc,hc] at hxy
  exact (hr i j).mp hxy

lemma hullArea_finset_small {T:Finset P} (h:T.card≤2) : hullArea (↑T:Set P)=0 := by
  classical
  have hcase:T.card=0∨T.card=1∨T.card=2:=by omega
  rcases hcase with h0|h1|h2
  · rw [Finset.card_eq_zero.mp h0,Finset.coe_empty, hullArea,convexHull_empty]
    simp
  · obtain ⟨x,hx⟩:=Finset.card_eq_one.mp h1
    rw [hx,Finset.coe_singleton,show ({x}:Set P)=({x,x}:Set P) by simp,hullArea_pair]
  · obtain ⟨x,y,_,he⟩:=Finset.card_eq_two.mp h2
    rw [he,Finset.coe_insert,Finset.coe_singleton,hullArea_pair]

/-- On a three-location configuration, every chosen subset has area either
    zero or the whole hull area, exactly according to its colors. -/
lemma subset_hull_eq_hit (p:ι→P) (h:(support p).card≤3) (r:ι→Fin 3)
    (hr:∀i j,r i=r j ↔ p i=p j) (J:Finset ι) :
    hullArea (p '' (↑J:Set ι))=if (J.image r).card=3 then labelHull p else 0 := by
  classical
  have hcard:=color_image_card p r hr J
  have hsub:J.image p⊆support p:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact (mem_support p (p i)).mpr ⟨i,rfl⟩
  have hlep:=Finset.card_le_card hsub
  rw [←Finset.coe_image]
  by_cases hh:(J.image r).card=3
  · rw [ite_eq_left hh]
    have he:J.image p=support p:=Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [he];rfl
  · rw [ite_eq_right hh]
    exact hullArea_finset_small (by omega)

theorem weightedSubsets_le_some_hit (collection:Finset (Finset ι)) (w:Finset ι→ℝ)
    (hw:∀ S,0≤w S) (p:ι→P) :
    ∃ r:ι→Fin 3, weightedSubsets collection w p≤labelHull p * hitWeight collection w r := by
  obtain ⟨q,hcard,harea,hobj⟩:=convex_relocation_reduce_to_three (weightedSubsets collection w)
    (weightedSubsets_move_convex collection w hw) p
  obtain ⟨r,hr⟩:=small_support_coloring q hcard
  refine ⟨r,hobj.trans_eq ?_⟩
  unfold weightedSubsets hitWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [subset_hull_eq_hit q hcard r hr J,harea]
  split_ifs <;> ring

omit [Fintype ι] in
lemma hitWeight_nonneg (collection:Finset (Finset ι)) (w:Finset ι→ℝ) (hw:∀S,0≤w S) (r:ι→Fin 3) :
    0≤hitWeight collection w r := by
  apply Finset.sum_nonneg
  intro J _
  split_ifs <;> simp [hw]

omit [Fintype ι] in
lemma hitWeight_nonsurjective (collection:Finset (Finset ι)) (w:Finset ι→ℝ)
    (r:ι→Fin 3) (hr:¬Function.Surjective r) : hitWeight collection w r=0 := by
  apply Finset.sum_eq_zero
  intro J _
  have hn:(J.image r).card≠3:=by
    intro h
    apply hr
    have H:J.image r=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using h)
    intro k
    have hk:k∈J.image r:=by rw [H];exact Finset.mem_univ _
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hk
    exact ⟨i,hi⟩
  simp [hn]

/-- There is a surjective maximizer of the finite combinatorial problem. -/
theorem hitWeight_best_surj (n:ℕ) (hn:3≤n) (collection:Finset (Finset (Fin n)))
    (w:Finset (Fin n)→ℝ) (hw:∀ S,0≤w S) :
    ∃ r:Fin n→Fin 3,Function.Surjective r ∧ ∀ q:Fin n→Fin 3,
      hitWeight collection w q≤hitWeight collection w r := by
  classical
  obtain ⟨r,_,hmax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin n→Fin 3))
    (hitWeight collection w) Finset.univ_nonempty
  by_cases hr:Function.Surjective r
  · exact ⟨r,hr,fun q=>hmax q (Finset.mem_univ _)⟩
  · refine ⟨balancedCluster n,balancedCluster_surjective n hn,?_⟩
    intro q
    exact (hmax q (Finset.mem_univ q)).trans
      (by rw [hitWeight_nonsurjective collection w r hr];exact hitWeight_nonneg collection w hw _)

lemma cluster_zero_kernel {n:ℕ} (r:Fin n→Fin 3) (i j:Fin n) :
    r i=r j ↔ cluster r 0 i=cluster r 0 j := by
  constructor
  · intro h;simp [cluster,h]
  · intro h
    apply Fin.ext
    have H:=parabola_injective (show parabola ((r i).val:ℝ)=parabola ((r j).val:ℝ) by simpa [cluster] using h)
    exact_mod_cast H

lemma cluster_support_card_le {n:ℕ} (r:Fin n→Fin 3) : (support (cluster r 0)).card≤3 := by
  classical
  let g:Fin 3→P:=fun j=>parabola j.val
  have hsub:support (cluster r 0)⊆(Finset.univ:Finset (Fin 3)).image g:=by
    intro x hx
    obtain ⟨i,rfl⟩:=(mem_support _ _).mp hx
    exact Finset.mem_image.mpr ⟨r i,Finset.mem_univ _,by simp [g,cluster]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

lemma weighted_cluster_zero {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r)
    (collection:Finset (Finset (Fin n))) (w:Finset (Fin n)→ℝ) :
    weightedSubsets collection w (cluster r 0)=hitWeight collection w r /2 := by
  have hH:labelHull (cluster r 0)=1/2:=by
    rw [labelHull,support_image,cluster_range_zero r hr,ear_area]
  unfold weightedSubsets hitWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro J _
  rw [subset_hull_eq_hit _ (cluster_support_card_le r) r (cluster_zero_kernel r) J,hH]
  split_ifs <;> ring

#print axioms weightedSubsets_le_some_hit
#print axioms hitWeight_best_surj
#print axioms weighted_cluster_zero
end Radnaasumberel
