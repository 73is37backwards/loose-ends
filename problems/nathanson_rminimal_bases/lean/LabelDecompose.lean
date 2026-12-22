module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

@[expose] public section
namespace NathansonRMinimal
open Finset
open scoped BigOperators
noncomputable section

/-- Decompose sums of natural number multisets into old values and an injectively
labelled finite group of new values, preserving multiplicities. -/
theorem finite_label_decompose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℕ) (hv : Function.Injective v) (D : Finset ℕ)
    (hdis : Disjoint D (univ.image v)) (t : Multiset ℕ)
    (ht : ∀ x∈t, x ∈ D ∪ univ.image v) :
    (t.filter (·∈univ.image v)).card = ∑ i, t.count (v i) ∧
    t.sum = (t.filter (·∈D)).sum + ∑ i, t.count (v i) * v i := by
  classical
  let V := (univ : Finset ι).image v
  let a := t.filter (·∈D)
  let b := t.filter (·∈V)
  have hpart : a+b=t := by
    apply Multiset.ext.mpr
    intro x
    by_cases hD : x∈D
    · have hV : x∉V := fun h=>Finset.disjoint_left.mp hdis hD h
      simp [a,b,Multiset.count_add,hD,hV]
    · by_cases hV : x∈V
      · simp [a,b,Multiset.count_add,hD,hV]
      · have hx : x∉t := by
          intro h
          rcases Finset.mem_union.mp (ht x h) with h|h
          · exact hD h
          · exact hV h
        simp [a,b,hD,hV,hx]
  have hb : ∀ x∈b,x∈V := by
    intro x hx
    exact (Multiset.mem_filter.mp hx).2
  have hc : b.card = ∑ i, t.count (v i) := by
    rw [← Multiset.sum_count_eq_card hb]
    have hmap : (∑ x∈V,b.count x) = ∑ i,b.count (v i) := by
      exact Finset.sum_image (fun _ _ _ _ h=>hv h)
    rw [hmap]
    apply Finset.sum_congr rfl
    intro i _
    exact Multiset.count_filter_of_pos (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hs : b.sum = ∑ i,t.count (v i)*v i := by
    have hsub : b.toFinset ⊆ V := fun x hx => hb x (Multiset.mem_toFinset.mp hx)
    rw [Finset.sum_multiset_count_of_subset b V hsub]
    have hmap : (∑ x∈V,b.count x • x) = ∑ i,b.count (v i) • v i := by
      exact Finset.sum_image (fun _ _ _ _ h=>hv h)
    rw [hmap]
    apply Finset.sum_congr rfl
    intro i _
    rw [show b.count (v i) = t.count (v i) from
      Multiset.count_filter_of_pos (Finset.mem_image_of_mem v (Finset.mem_univ i))]
    simp
  refine ⟨hc,?_⟩
  change t.sum = a.sum + ∑ i,t.count (v i)*v i
  calc
    t.sum = (a+b).sum := congrArg Multiset.sum hpart.symm
    _ = a.sum+b.sum := Multiset.sum_add _ _
    _ = _ := by rw [hs]

/-- A bound for the old part of any such multiset. -/
theorem old_sum_le_card_mul (D : Finset ℕ) (M : ℕ) (hD : ∀ x∈D,x≤M)
    (t : Multiset ℕ) :
    (t.filter (·∈D)).sum ≤ (t.filter (·∈D)).card * M := by
  have H := Multiset.sum_le_card_nsmul (t.filter (·∈D)) M
    (fun x hx=>hD x (Multiset.mem_filter.mp hx).2)
  simpa [nsmul_eq_mul] using H

#print axioms finite_label_decompose
#print axioms old_sum_le_card_mul
end
end NathansonRMinimal
