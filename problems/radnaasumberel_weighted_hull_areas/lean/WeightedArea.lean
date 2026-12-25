module

public import problems.radnaasumberel_weighted_hull_areas.lean.GeneralReduction
public import problems.radnaasumberel_weighted_hull_areas.lean.StrictApprox
public import problems.radnaasumberel_weighted_hull_areas.lean.BalancedCluster
public import problems.radnaasumberel_weighted_hull_areas.lean.UnorderedBridge

@[expose] public section


noncomputable section
set_option maxHeartbeats 1000000
open Set Finset Filter
open scoped BigOperators Topology
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]
local instance weightedAreaLabelDecEq : DecidableEq ι := Classical.decEq ι

/-- Weighted unordered triangle area of a finite labelled family. -/
def weightedArea (w:Finset ι→ℝ) (p:ι→P) : ℝ :=
    ∑ S ∈ (Finset.univ:Finset ι).powersetCard 3, w S * hullArea (p '' (↑S:Set ι))

/-- The weight of triples receiving all three colors. -/
def rainbowWeight (w:Finset ι→ℝ) (r:ι→Fin 3) : ℝ :=
    ∑ S ∈ (Finset.univ:Finset ι).powersetCard 3, if (S.image r).card=3 then w S else 0

omit [Fintype ι] in
lemma image_triangle_area (p:ι→P) {S:Finset ι} {a b c:ι} (h:S={a,b,c}) :
    hullArea (p '' (↑S:Set ι))=triArea (p a) (p b) (p c) := by
  rw [h]; simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,triArea_eq]

omit [Fintype ι] in
lemma image_triangle_convex (p:ι→P) (b:P) {S:Finset ι} (hS:S.card=3) :
    ConvexOn ℝ univ (fun z=>hullArea (move p b z '' (↑S:Set ι))) := by
  obtain ⟨i,j,k,_,_,_,he⟩:=Finset.card_eq_three.mp hS
  simpa only [image_triangle_area _ he] using triangle_move_convex p b i j k

/-- Nonnegative triple weights preserve convexity under common-location relocation. -/
theorem weightedArea_move_convex (w:Finset ι→ℝ) (hw:∀ S,0≤w S) (p:ι→P) (b:P) :
    ConvexOn ℝ univ (fun z=>weightedArea w (move p b z)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy s t hs ht hst
  unfold weightedArea
  calc
    (∑ S ∈ (Finset.univ:Finset ι).powersetCard 3, w S * hullArea (move p b (s • x+t • y) '' (↑S:Set ι))) ≤
        ∑ S ∈ (Finset.univ:Finset ι).powersetCard 3,
          w S*(s*hullArea (move p b x '' (↑S:Set ι))+t*hullArea (move p b y '' (↑S:Set ι))) := by
      apply Finset.sum_le_sum; intro S hS
      exact mul_le_mul_of_nonneg_left ((image_triangle_convex p b (Finset.mem_powersetCard.mp hS).2).2 hx hy hs ht hst) (hw S)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,smul_eq_mul,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

omit [Fintype ι] in
lemma area_zero_of_not_inj (p:ι→P) {S:Finset ι} (hS:S.card=3) (hn:¬Set.InjOn p (↑S:Set ι)) :
    hullArea (p '' (↑S:Set ι))=0 := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩:=Finset.card_eq_three.mp hS
  rw [image_triangle_area p he]
  by_cases h1:p a=p b
  · rw [h1]; exact triArea_zero_left _ _
  by_cases h2:p a=p c
  · rw [h2]; exact triArea_zero_outer _ _
  by_cases h3:p b=p c
  · rw [h3]; exact triArea_zero_right _ _
  exfalso; apply hn
  rw [he]
  intro x hx y hy H
  simp only [Finset.coe_insert,Finset.coe_singleton,mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp_all

lemma rainbow_nonneg (w:Finset ι→ℝ) (hw:∀ S,0≤w S) (r:ι→Fin 3) : 0≤rainbowWeight w r := by
  unfold rainbowWeight
  apply Finset.sum_nonneg; intro S _; split_ifs <;> simp [hw]

lemma rainbow_zero_of_nonsurjective (w:Finset ι→ℝ) (r:ι→Fin 3) (hr:¬Function.Surjective r) :
    rainbowWeight w r=0 := by
  unfold rainbowWeight
  apply Finset.sum_eq_zero; intro S _
  have he:(S.image r).card≠3 := by
    intro H; apply hr
    have hh:S.image r=Finset.univ:=Finset.eq_univ_of_card (S.image r) (by simpa using H)
    intro i
    have hi:i∈S.image r:=by rw [hh]; exact Finset.mem_univ _
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hi
    exact ⟨j,hj⟩
  simp [he]

/-- Small support configurations are colorable with three colors, respecting all coincidences. -/
lemma small_support_coloring (p:ι→P) (h:(support p).card≤3) :
    ∃ r:ι→Fin 3, ∀ i j,r i=r j ↔ p i=p j := by
  classical
  have hcard:Fintype.card ↥(support p)≤3 := by rw [Fintype.card_coe]; exact h
  let e:= (Fin.castLE hcard) ∘ (Fintype.equivFin ↥(support p))
  have he:Function.Injective e := (Fin.castLE_injective hcard).comp (Equiv.injective _)
  let r (i:ι):Fin 3 := e ⟨p i,(mem_support p (p i)).mpr ⟨i,rfl⟩⟩
  refine ⟨r,?_⟩
  intro i j
  constructor
  · intro H; exact congrArg Subtype.val (he H)
  · intro H; exact congrArg e (Subtype.ext H)

/-- For at most three support points, a coloring encodes the geometric contribution. -/
lemma weighted_small_bound (w:Finset ι→ℝ) (hw:∀ S,0≤w S) (p:ι→P) (h:(support p).card≤3)
    (harea:labelHull p=1) : ∃ r:ι→Fin 3, weightedArea w p≤rainbowWeight w r := by
  obtain ⟨r,hr⟩:=small_support_coloring p h
  refine ⟨r,?_⟩
  unfold weightedArea rainbowWeight
  apply Finset.sum_le_sum
  intro S hS
  have hs : S.card=3 := (Finset.mem_powersetCard.mp hS).2
  by_cases hh:(S.image r).card=3
  · simp only [hh,ite_true]
    have hsub:p '' (↑S:Set ι)⊆(↑(support p):Set P):=by
      rintro _ ⟨i,_,rfl⟩; exact (mem_support p (p i)).mpr ⟨i,rfl⟩
    have H:= hullArea_mono_finite (support p).finite_toSet hsub
    change hullArea (p '' (↑S:Set ι))≤labelHull p at H
    rw [harea] at H
    simpa using mul_le_mul_of_nonneg_left H (hw S)
  · simp only [hh,ite_false]
    have hn:¬Set.InjOn p (↑S:Set ι) := by
      intro H; apply hh
      calc (S.image r).card=S.card := by
            apply Finset.card_image_of_injOn
            intro i hi j hj hij; exact H hi hj ((hr i j).mp hij)
           _=3:=hs
    rw [area_zero_of_not_inj p hs hn,mul_zero]

/-- General upper bound: choose a coloring whose rainbow weight dominates the geometric sum. -/
theorem weightedArea_le_some_rainbow (w:Finset ι→ℝ) (hw:∀ S,0≤w S) (p:ι→P)
    (harea:labelHull p=1) : ∃ r:ι→Fin 3, weightedArea w p≤rainbowWeight w r := by
  obtain ⟨q,hcard,harea',hobj⟩:=convex_relocation_reduce_to_three (weightedArea w) (weightedArea_move_convex w hw) p
  obtain ⟨r,hr⟩:=weighted_small_bound w hw q hcard (harea'.trans harea)
  exact ⟨r,hobj.trans hr⟩

/-- Some optimal three-coloring is surjective, since a nonsurjective coloring gives zero
    and every rainbow weight is nonnegative. -/
theorem best_surjective_coloring (n:ℕ) (hn:3≤n) (w:Finset (Fin n)→ℝ) (hw:∀ S,0≤w S) :
    ∃ r:Fin n→Fin 3, Function.Surjective r ∧ ∀ q:Fin n→Fin 3,rainbowWeight w q≤rainbowWeight w r := by
  classical
  obtain ⟨r,_,hmax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin n→Fin 3)) (rainbowWeight w) Finset.univ_nonempty
  by_cases hr:Function.Surjective r
  · exact ⟨r,hr,fun q=>hmax q (Finset.mem_univ _)⟩
  · have h0:=rainbow_zero_of_nonsurjective w r hr
    refine ⟨balancedCluster n,balancedCluster_surjective n hn,?_⟩
    intro q
    have H:=hmax q (Finset.mem_univ q)
    rw [h0] at H
    exact H.trans (rainbow_nonneg w hw _)

#print axioms weightedArea_le_some_rainbow
#print axioms best_surjective_coloring
end Radnaasumberel
