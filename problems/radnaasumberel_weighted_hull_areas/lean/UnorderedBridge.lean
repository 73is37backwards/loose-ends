module

public import problems.radnaasumberel_weighted_hull_areas.lean.LabelBound
public import Mathlib.Data.Finset.Powerset

@[expose] public section


noncomputable section
set_option maxHeartbeats 1000000
open Set Finset
open scoped BigOperators
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]
local instance unorderedBridgeLabelDecEq : DecidableEq ι := Classical.decEq ι

private def indexTriple (t:ι×ι×ι) : Finset ι := by classical exact {t.1,t.2.1,t.2.2}

private def distinctTriples : Finset (ι×ι×ι) := by classical exact Finset.univ.filter (fun t=>(indexTriple t).card=3)

omit [Fintype ι] in
private lemma card_triple_iff (i j k:ι) : (indexTriple (i,j,k)).card=3 ↔ i≠j ∧ i≠k ∧ j≠k := by
  classical
  change ({i,j,k}:Finset ι).card=3 ↔ _
  by_cases hij:i=j
  · subst j
    have H:=Finset.card_le_two (a:=i) (b:=k)
    simp
    omega
  by_cases hik:i=k
  · subst k
    have H:=Finset.card_le_two (a:=i) (b:=j)
    have he:({i,j,i}:Finset ι)={i,j}:=by ext x; simp; tauto
    rw [he]
    simp
    omega
  by_cases hjk:j=k
  · subst k
    have H:=Finset.card_le_two (a:=i) (b:=j)
    simp
    omega
  have hi:i∉({j,k}:Finset ι):=by simp [hij,hik]
  have hj:j∉({k}:Finset ι):=by simp [hjk]
  rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hj,Finset.card_singleton]
  simp [hij,hik,hjk]

omit [Fintype ι] in
private lemma area_zero_nondistinct (p:ι→P) (t:ι×ι×ι) (h:(indexTriple t).card≠3) :
    triArea (p t.1) (p t.2.1) (p t.2.2)=0 := by
  rcases t with ⟨i,j,k⟩
  simp only [ne_eq,card_triple_iff] at h
  by_cases hij:i=j
  · subst j; exact triArea_zero_left _ _
  by_cases hik:i=k
  · subst k; exact triArea_zero_outer _ _
  by_cases hjk:j=k
  · subst k; exact triArea_zero_right _ _
  exact False.elim (h ⟨hij,hik,hjk⟩)

private lemma ordered_eq_filtered (p:ι→P) :
    orderedArea p=∑ t∈(distinctTriples:Finset (ι×ι×ι)),triArea (p t.1) (p t.2.1) (p t.2.2) := by
  classical
  unfold distinctTriples
  rw [Finset.sum_filter]
  have H : (∑ i:ι×ι×ι,triArea (p i.1) (p i.2.1) (p i.2.2))=orderedArea p := by
    rw [Fintype.sum_prod_type]
    unfold orderedArea
    apply Finset.sum_congr rfl
    intro i _; exact Fintype.sum_prod_type (fun j:ι×ι=>triArea (p i) (p j.1) (p j.2))
  rw [← H]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h:(indexTriple t).card=3
  · simp [h]
  · simp [h,area_zero_nondistinct p t h]

private def sixPerms (a b c:ι) : Finset (ι×ι×ι) := by classical exact
    {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}

private lemma exact_fiber {a b c:ι} (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    ((distinctTriples:Finset (ι×ι×ι)).filter (fun t=>indexTriple t=({a,b,c}:Finset ι)))=sixPerms a b c := by
  classical
  ext t
  rcases t with ⟨i,j,k⟩
  simp only [distinctTriples,Finset.mem_filter,Finset.mem_univ,true_and,sixPerms,Finset.mem_insert,Finset.mem_singleton]
  rw [card_triple_iff]
  change ((i≠j ∧ i≠k ∧ j≠k) ∧ ({i,j,k}:Finset ι)={a,b,c}) ↔ _
  constructor
  · rintro ⟨⟨hij,hik,hjk⟩,he⟩
    have hi:i∈({a,b,c}:Finset ι):=by rw [← he]; simp
    have hj:j∈({a,b,c}:Finset ι):=by rw [← he]; simp
    have hk:k∈({a,b,c}:Finset ι):=by rw [← he]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj hk
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl <;> simp_all
  · rintro (he|he|he|he|he|he) <;> cases he
    all_goals refine ⟨⟨by tauto,by tauto,by tauto⟩,?_⟩
    all_goals ext x; simp only [Finset.mem_insert,Finset.mem_singleton]
    all_goals tauto

private lemma fiber_sum (p:ι→P) {a b c:ι} (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    (∑ t∈(distinctTriples:Finset (ι×ι×ι)) with indexTriple t=({a,b,c}:Finset ι),
      triArea (p t.1) (p t.2.1) (p t.2.2))=6*triArea (p a) (p b) (p c) := by
  classical
  rw [exact_fiber hab hac hbc]
  simp [sixPerms,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  have habc : triArea (p b) (p a) (p c)=triArea (p a) (p b) (p c) := triArea_swap12 _ _ _
  have hacb : triArea (p a) (p c) (p b)=triArea (p a) (p b) (p c) := triArea_swap23 _ _ _
  have hbca : triArea (p b) (p c) (p a)=triArea (p a) (p b) (p c) := (triArea_swap23 _ _ _).trans habc
  have hcab : triArea (p c) (p a) (p b)=triArea (p a) (p b) (p c) := (triArea_swap12 _ _ _).trans hacb
  have hcba : triArea (p c) (p b) (p a)=triArea (p a) (p b) (p c) := (triArea_swap23 _ _ _).trans hcab
  rw [habc,hacb,hbca,hcab,hcba]
  ring

/-- The area sum is literally over unordered three-element label subsets,
    i.e. every subtriangle is counted exactly once as in the original problem. -/
theorem totalArea_unordered (p:ι→P) : totalArea p =
    ∑ S ∈ (Finset.univ:Finset ι).powersetCard 3, hullArea (p '' (↑S:Set ι)) := by
  classical
  have H := Finset.sum_fiberwise_of_maps_to (s:=(distinctTriples:Finset (ι×ι×ι)))
    (t:=(Finset.univ:Finset ι).powersetCard 3) (g:=indexTriple)
    (fun t ht=>Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp ht).2⟩)
    (fun t=>triArea (p t.1) (p t.2.1) (p t.2.2))
  have hinner : ∀ S∈(Finset.univ:Finset ι).powersetCard 3,
      (∑ t∈(distinctTriples:Finset (ι×ι×ι)) with indexTriple t=S,
        triArea (p t.1) (p t.2.1) (p t.2.2))=
      6*hullArea (p '' (↑S:Set ι)) := by
    intro S hS
    obtain ⟨a,b,c,hab,hac,hbc,he⟩:=Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hS).2
    rw [he,fiber_sum p hab hac hbc]
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,triArea_eq]
  have hsum : (∑ S ∈ (Finset.univ:Finset ι).powersetCard 3,
      ∑ t∈(distinctTriples:Finset (ι×ι×ι)) with indexTriple t=S,
        triArea (p t.1) (p t.2.1) (p t.2.2))=
      6*(∑ S ∈ (Finset.univ:Finset ι).powersetCard 3,hullArea (p '' (↑S:Set ι))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hinner
  rw [H,← ordered_eq_filtered] at hsum
  unfold totalArea
  linarith

#print axioms totalArea_unordered
end Radnaasumberel
