module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace Clique610
open Finset
open scoped BigOperators

/-- Truncated weighted subset count, proved by the insertion recurrence rather
than an enumeration or an entropy inequality. -/
theorem sum_small_subsets_le_pow {V:Type*} [DecidableEq V] (R:Finset V) (a:V→ℝ)
    (ha:∀x∈R,0≤a x) (t:ℕ) :
    (∑ A ∈ R.powerset.filter (fun A => A.card ≤ t), ∏ x ∈ A, a x) ≤
      (1+∑ x∈R,a x)^t := by
  induction R using Finset.induction_on generalizing t with
  | empty =>
    rw [powerset_empty]
    have E : ({∅}:Finset (Finset V)).filter (fun A=>A.card≤t)={∅} := by ext A; simp; intro h; subst A; simp
    rw [E]
    simp
  | @insert x R hx ih =>
    by_cases h0:t=0
    · subst t
      have E : (insert x R).powerset.filter (fun A:Finset V=>A.card≤0)={∅} := by
        ext A
        simp
        intro h; subst A; simp
      rw [E]
      simp
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h0
    have haR : ∀y∈R,0≤a y := fun y hy=>ha y (mem_insert_of_mem hy)
    have hax : 0≤a x := ha x (mem_insert_self _ _)
    have hsplit : ((insert x R).powerset.filter (fun A:Finset V=>A.card≤k+1)) =
      (R.powerset.filter (fun A:Finset V=>A.card≤k+1)) ∪
        ((R.powerset.filter (fun A:Finset V=>A.card≤k)).image (insert x)) := by
      rw [powerset_insert,filter_union,filter_image]
      congr 2
      ext A
      simp only [mem_filter]
      constructor
      · rintro ⟨hA,hc⟩
        rw [card_insert_of_notMem (notMem_of_mem_powerset_of_notMem hA hx)] at hc
        exact ⟨hA,by omega⟩
      · rintro ⟨hA,hc⟩
        rw [card_insert_of_notMem (notMem_of_mem_powerset_of_notMem hA hx)]
        exact ⟨hA,by omega⟩
    have hdisj : Disjoint (R.powerset.filter (fun A:Finset V=>A.card≤k+1))
        ((R.powerset.filter (fun A:Finset V=>A.card≤k)).image (insert x)) := by
      rw [disjoint_left]
      intro A hA hB
      have hn := notMem_of_mem_powerset_of_notMem (mem_filter.mp hA).1 hx
      obtain ⟨B,hB,rfl⟩:=mem_image.mp hB
      exact hn (mem_insert_self _ _)
    rw [hsplit,sum_union hdisj,sum_image]
    · have hprod (A:Finset V) (hA:A∈R.powerset.filter (fun A:Finset V=>A.card≤k)) :
          (∏ y∈insert x A,a y)=a x*(∏y∈A,a y) :=
        prod_insert (notMem_of_mem_powerset_of_notMem (mem_filter.mp hA).1 hx)
      rw [sum_congr rfl hprod,←mul_sum,sum_insert hx]
      have hsum : 0≤∑ y∈R,a y := sum_nonneg haR
      let u:ℝ:=1+∑ y∈R,a y
      have hu:0≤u:=by dsimp [u]; positivity
      have H1:=ih haR (k+1)
      have H2:=mul_le_mul_of_nonneg_left (ih haR k) hax
      calc
        _ ≤ u^(k+1)+a x*u^k := add_le_add H1 H2
        _ = u^k*(u+a x) := by rw [pow_succ];ring
        _ ≤ (u+a x)^k*(u+a x) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu (by linarith) k) (by positivity)
        _ = _ := by
          rw [←pow_succ]
          have E : u+a x=1+(a x+∑ y∈R,a y) := by unfold u; ring
          rw [E]
    · intro A hA B hB he
      have hna := notMem_of_mem_powerset_of_notMem (mem_filter.mp hA).1 hx
      have hnb := notMem_of_mem_powerset_of_notMem (mem_filter.mp hB).1 hx
      have H := congrArg (fun s:Finset V=>s.erase x) he
      simpa only [erase_insert hna,erase_insert hnb] using H

theorem card_small_subsets_le_pow {V:Type*} [DecidableEq V] (R:Finset V) (t:ℕ) :
    ((R.powerset.filter (fun A=>A.card≤t)).card:ℝ)≤(1+(R.card:ℝ))^t := by
  simpa using sum_small_subsets_le_pow R (fun _=>1) (fun _ _=>zero_le_one) t

end Clique610
#print axioms Clique610.sum_small_subsets_le_pow
#print axioms Clique610.card_small_subsets_le_pow
