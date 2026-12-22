module

public import problems.nathanson_linear_forms_comparison.lean.Coverage
public import problems.nathanson_linear_forms_comparison.lean.Repeated

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000
set_option maxRecDepth 2000
local instance finiteLocalClassicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {K Ω : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype Ω] [Nonempty Ω]

theorem prob_union_bound_const {T I : Type*} [Fintype T] [Fintype I]
    (P : I→T→Prop) (b : ℝ) (hb : ∀ i,prob (P i)≤b) :
    prob (fun s => ∃ i,P i s) ≤ Fintype.card I*b := by
  classical
  calc
    _ ≤ ∑ i,prob (P i) := prob_exists_le P
    _ ≤ ∑ _ : I,b := sum_le_sum (fun i _ => hb i)
    _ = _ := by simp

theorem exists_three_good {T : Type*} [Fintype T] [Nonempty T]
    (P Q R : T→Prop) (h : prob P+prob Q+prob R<1) :
    ∃ s,¬P s ∧ ¬Q s ∧ ¬R s := by
  classical
  let F : Fin 3→T→Prop := fun i =>
    if i=0 then P else if i=1 then Q else R
  have H : (∑ i,prob (F i))<1 := by
    rw [Fin.sum_univ_three]
    simpa [F] using h
  obtain ⟨s,hs⟩ := exists_no_failure F H
  exact ⟨s,by simpa [F] using hs 0,by simpa [F] using hs 1,by simpa [F] using hs 2⟩

theorem local_from_good_sample {h r L : ℕ} (u w : Fin h→K) (P : Ω→Prop)
    (s : Samples L K Ω)
    (hc' : ∀ y : K,∀ a : Fin (h*r)→K,¬coverEvent u P y (univ.image a) s)
    (hr' : ∀ Q : RepeatPatterns h,¬repeatEvent w P Q s)
    (hw' : ∀ y : K,∀ Q : Patterns h r,¬patternEvent u w P y Q s) :
    ∃ B : Finset K,
      (∀ y : K,∃ x : Fin h→K,(∀ i,x i∈B) ∧ eval u x=y) ∧
      ¬∃ x : Fin h→K,(∀ i,x i∈B) ∧ eval w x=1 := by
  classical
  have hcov := cover_all_of_tuple_events u P s hc'
  have hrep : ∀ x : Fin h→K,(∀ i,x i∈presentSet P s) → eval w x=1 → Injective x := by
    intro x hx hxe
    by_contra hn'
    obtain ⟨Q,hQ⟩ := actual_repeat_to_pattern w P s x
      (fun i => (mem_presentSet P s _).mp (hx i)) hxe hn'
    exact hr' Q hQ
  have hb : ¬∃ (y : K) (a b : Fin r→Fin h→K),
      (∀ j,Injective (a j)) ∧ (∀ j,Injective (b j)) ∧
      (∀ j i,a j i∈presentSet P s) ∧ (∀ j i,b j i∈presentSet P s) ∧
      (∀ j,eval u (a j)=y) ∧ (∀ j,eval w (b j)=1) ∧
      (∀ j j',j≠j' → Disjoint (Set.range (a j)) (Set.range (a j'))) ∧
      (∀ j,∃ i i',a j i=b j i') := by
    rintro ⟨y,a,b,ha,hb,hpa,hpb,hay,hb1,hd,ht⟩
    obtain ⟨Q,hQ⟩ := actual_to_pattern u w P s y a b ha hb
      (fun j i => (mem_presentSet P s _).mp (hpa j i))
      (fun j i => (mem_presentSet P s _).mp (hpb j i)) hay hb1 hd ht
    exact hw' y Q hQ
  exact ⟨deleteBad w (presentSet P s),deletion_succeeds u w _ hcov hrep hb⟩


#print axioms local_from_good_sample
end
end NathansonComparison
