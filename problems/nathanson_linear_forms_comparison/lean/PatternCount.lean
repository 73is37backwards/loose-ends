module

public import problems.nathanson_linear_forms_comparison.lean.Pattern
public import problems.nathanson_linear_forms_comparison.lean.FieldCount

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false

variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]

theorem tupleRow_eval {h : ℕ} (u : Fin h→K) (a : Fin h→V) (x : V→K) :
    (∑ z,tupleRow u a z*x z) = ∑ i,u i*x (a i) := by
  classical
  unfold tupleRow
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

/-- Number of realizations of one incidence pattern. -/
theorem witness_pattern_count {h r : ℕ} (hh : 0<h)
    (u w : Fin h→K) (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : K), ¬ ∀ i,w i=c*u (e i))
    (a b : Fin r→Fin h→V)
    (ha : ∀ j,Injective (a j)) (hb : ∀ j,Injective (b j))
    (hd : ∀ j j',j≠j' → Disjoint (Set.range (a j)) (Set.range (a j')))
    (htouch : ∀ j,∃ i i',a j i=b j i')
    (hcover : ∀ z,∃ j i,a j i=z ∨ b j i=z)
    (y : K) :
    let R := Module.finrank K (Submodule.span K
      (Set.range (Sum.elim (fun j => tupleRow u (a j))
        (fun j => tupleRow w (b j)) : Fin r ⊕ Fin r→V→K)))
    (univ.filter (fun x : V→K => Injective x ∧
        (∀ j,∑ i,u i*x (a j i)=y) ∧ (∀ j,∑ i,w i*x (b j i)=1))).card
      ≤ (Fintype.card K)^(Fintype.card V-R) ∧ Fintype.card V+r≤h*R := by
  classical
  dsimp only
  constructor
  · refine (card_le_card ?_).trans (affine_count
      (Sum.elim (fun j => tupleRow u (a j)) (fun j => tupleRow w (b j)))
      (Sum.elim (fun _ => y) (fun _ => 1)))
    intro x hx
    obtain ⟨_,_,h1,h2⟩ := mem_filter.mp hx
    rw [mem_affineSolutions]
    intro j
    cases j with
    | inl j =>
      change (∑ z,tupleRow u (a j) z*x z)=y
      rw [tupleRow_eval]
      exact h1 j
    | inr j =>
      change (∑ z,tupleRow w (b j) z*x z)=1
      rw [tupleRow_eval]
      exact h2 j
  · exact witness_pattern_rank hh u w hu hw hn a b ha hb hd htouch hcover

/-- An incidence pattern can be encoded in at most 2rh abstract labels.
The equations and all intersections are preserved. -/
theorem encode_pattern {h r : ℕ} (a b : Fin r→Fin h→K) :
    ∃ (v : ℕ) (av bv : Fin r→Fin h→Fin v) (x : Fin v→K),
      v≤2*r*h ∧ Injective x ∧
      (∀ j i,x (av j i)=a j i) ∧ (∀ j i,x (bv j i)=b j i) ∧
      (∀ z,∃ j i,av j i=z ∨ bv j i=z) := by
  classical
  let Occ := (Fin r ⊕ Fin r) × Fin h
  let z : Occ→K := fun ji => Sum.elim (fun j => a j ji.2) (fun j => b j ji.2) ji.1
  let I := univ.image z
  let v := I.card
  let E := Fintype.equivFin ↥I
  have hc : Fintype.card ↥I=v := Fintype.card_coe _
  let E' : ↥I ≃ Fin v := E.trans (finCongr hc)
  let x : Fin v→K := fun t => (E'.symm t).val
  have hz : ∀ i,z i∈I := fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let p : Occ→Fin v := fun i => E' ⟨z i,hz i⟩
  have hp : ∀ i,x (p i)=z i := by
    intro i
    simp [p,x]
  have hpi : Surjective p := by
    intro t
    obtain ⟨i,_,hi⟩ := mem_image.mp (E'.symm t).property
    refine ⟨i,?_⟩
    apply E'.symm.injective
    simp only [p,Equiv.symm_apply_apply]
    exact Subtype.ext hi
  refine ⟨v,fun j i => p (Sum.inl j,i),fun j i => p (Sum.inr j,i),x,?_,?_,?_,?_,?_⟩
  · dsimp [v,I]
    exact card_image_le.trans (by simp [Occ,two_mul,add_mul])
  · exact Subtype.val_injective.comp E'.symm.injective
  · intro j i; exact hp (Sum.inl j,i)
  · intro j i; exact hp (Sum.inr j,i)
  · intro t
    obtain ⟨⟨j,i⟩,hj⟩ := hpi t
    cases j with
    | inl j => exact ⟨j,i,Or.inl hj⟩
    | inr j => exact ⟨j,i,Or.inr hj⟩

#print axioms witness_pattern_count
#print axioms encode_pattern
end
end NathansonComparison
