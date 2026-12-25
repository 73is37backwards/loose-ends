module

public import problems.radnaasumberel_weighted_hull_areas.lean.LabelArea

@[expose] public section


noncomputable section
set_option maxHeartbeats 1000000
open Set Finset
open scoped BigOperators
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]

def multiplicity (p:ι→P) (z:P) : ℕ := by classical exact (Finset.univ.filter (fun i=>p i=z)).card

lemma sum_labels (p:ι→P) (f:P→ℝ) :
    ∑ i,f (p i) = ∑ z∈support p,(multiplicity p z:ℝ)*f z := by
  classical
  calc
    ∑ i,f (p i) = ∑ z∈support p,∑ i∈Finset.univ with p i=z,f (p i) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro i _; exact (mem_support p (p i)).mpr ⟨i,rfl⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [show (∑ i∈Finset.univ with p i=z,f (p i))=∑ i∈Finset.univ with p i=z,f z by
        apply Finset.sum_congr rfl
        intro i hi; rw [(Finset.mem_filter.mp hi).2]]
      simp [multiplicity,Finset.sum_const,nsmul_eq_mul]

lemma sum_multiplicity (p:ι→P) : ∑ z∈support p,multiplicity p z=Fintype.card ι := by
  classical
  have H := Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ:Finset ι)) (t:=support p)
    (g:=p) (fun i _=>(mem_support p (p i)).mpr ⟨i,rfl⟩) (fun _=>1:ι→ℕ)
  simpa [multiplicity] using H

lemma orderedArea_grouped (p:ι→P) :
    orderedArea p = ∑ a∈support p,∑ b∈support p,∑ c∈support p,
      (multiplicity p a:ℝ)*(multiplicity p b:ℝ)*(multiplicity p c:ℝ)*triArea a b c := by
  unfold orderedArea
  rw [sum_labels p (fun a=>∑ j,∑ k,triArea a (p j) (p k))]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_labels p (fun b=>∑ k,triArea a b (p k))]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [sum_labels p (fun c=>(multiplicity p a:ℝ)*((multiplicity p b:ℝ)*triArea a b c))]
  apply Finset.sum_congr rfl
  intro c _; ring

lemma labelHull_triangle (p:ι→P) (a b c:P) (hs : (↑(support p):Set P)={a,b,c}) :
    labelHull p=triArea a b c := by
  unfold labelHull; rw [hs,triArea_eq]

/-- Exactly three distinct locations: only triples taking one label at each point contribute. -/
theorem total_three (p:ι→P) {a b c:P} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (hs : support p={a,b,c}) :
    totalArea p = (multiplicity p a:ℝ)*(multiplicity p b:ℝ)*(multiplicity p c:ℝ)*labelHull p := by
  classical
  have hset : (↑(support p):Set P)={a,b,c}:=by rw [hs]; simp
  have ha : a∉({b,c}:Finset P) := by simp [hab,hac]
  have hb : b∉({c}:Finset P) := by simp [hbc]
  unfold totalArea
  rw [orderedArea_grouped,hs,labelHull_triangle p a b c hset]
  simp only [Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_singleton,
    triArea_zero_left,triArea_zero_outer,triArea_zero_right,mul_zero,add_zero,zero_add]
  have habc : triArea b a c=triArea a b c := triArea_swap12 b a c
  have hacb : triArea a c b=triArea a b c := triArea_swap23 a c b
  have hbca : triArea b c a=triArea a b c := (triArea_swap23 b c a).trans habc
  have hcab : triArea c a b=triArea a b c := (triArea_swap12 c a b).trans hacb
  have hcba : triArea c b a=triArea a b c := (triArea_swap23 c b a).trans hcab
  rw [habc,hacb,hbca,hcab,hcba]
  ring

/-- The area sum vanishes if there are at most two distinct locations. -/
lemma total_small (p:ι→P) (hc:(support p).card≤2) : totalArea p=0 := by
  classical
  have hh : (support p).card=0 ∨ (support p).card=1 ∨ (support p).card=2 := by omega
  unfold totalArea; rw [orderedArea_grouped]
  rcases hh with h|h|h
  · rw [Finset.card_eq_zero.mp h]; simp
  · obtain ⟨a,hs⟩ := Finset.card_eq_one.mp h
    rw [hs]; simp [triArea_zero_left]
  · obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp h
    have ha:a∉({b}:Finset P):=by simp [hab]
    rw [hs]
    simp [Finset.sum_insert ha,triArea_zero_left,triArea_zero_outer,triArea_zero_right]

/-- The sharp balanced bound holds for every labelled family with at most three locations. -/
theorem small_support_bound (p:ι→P) (hc:(support p).card≤3) :
    totalArea p≤(balanced (Fintype.card ι):ℝ)*labelHull p := by
  classical
  by_cases h : (support p).card≤2
  · rw [total_small p h]
    exact mul_nonneg (Nat.cast_nonneg _) (labelHull_nonneg p)
  have h3 : (support p).card=3 := by omega
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := Finset.card_eq_three.mp h3
  rw [total_three p hab hac hbc hs]
  have ha : a∉({b,c}:Finset P) := by simp [hab,hac]
  have hb : b∉({c}:Finset P) := by simp [hbc]
  have hn := sum_multiplicity p
  rw [hs,Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_singleton] at hn
  have hprod := product_le_balanced (multiplicity p a) (multiplicity p b) (multiplicity p c)
    (Fintype.card ι) (by omega : multiplicity p a+multiplicity p b+multiplicity p c=Fintype.card ι)
  have hprod' : (multiplicity p a:ℝ)*(multiplicity p b:ℝ)*(multiplicity p c:ℝ)≤balanced (Fintype.card ι) := by exact_mod_cast hprod
  exact mul_le_mul_of_nonneg_right hprod' (labelHull_nonneg p)

#print axioms orderedArea_grouped
#print axioms total_three
#print axioms small_support_bound
end Radnaasumberel
