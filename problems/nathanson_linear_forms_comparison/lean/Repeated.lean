module

public import problems.nathanson_linear_forms_comparison.lean.BadPattern

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1000
local instance repeatedClassicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {K Ω : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype Ω] [Nonempty Ω]

abbrev RepeatPatterns (h : ℕ) := Σ v : Fin h, Fin h→Fin v.val

def repeatRealizations {h : ℕ} (w : Fin h→K) (Q : RepeatPatterns h) :
    Finset (Fin Q.1.val→K) :=
  univ.filter (fun x => Injective x ∧ eval w (x ∘ Q.2)=1)

def repeatEvent {h L : ℕ} (w : Fin h→K) (P : Ω→Prop) (Q : RepeatPatterns h)
    (s : Samples L K Ω) : Prop :=
  Surjective Q.2 ∧ ∃ x∈repeatRealizations w Q,∀ z,present P s (x z)

theorem repeat_event_bound {h L : ℕ} (w : Fin h→K) (P : Ω→Prop) [DecidablePred P]
    (Q : RepeatPatterns h) (bndVal : ℝ) (hbndNonneg : 0≤bndVal)
    (bnd : ∀ v : ℕ, v<h → 0<v →
      ((Fintype.card K:ℝ)^(v-1))*((L:ℝ)*prob P)^v ≤ bndVal)
    : prob (repeatEvent w P Q : Samples L K Ω→Prop) ≤ bndVal := by
  classical
  by_cases hv : Surjective Q.2
  · have hpr : (repeatEvent w P Q : Samples L K Ω→Prop) =
        (fun s => ∃ x∈repeatRealizations w Q,∀ z,present P s (x z)) := by
      funext s
      simp [repeatEvent,hv]
    rw [prob_event_congr _ _ (fun s => by rw [congrFun hpr s])]
    by_cases hrow : ∃ i,tupleRow w Q.2 i≠0
    · obtain ⟨i,hi⟩ := hrow
      have hCount : (repeatRealizations w Q).card≤(Fintype.card K)^(Q.1.val-1) := by
        have hSub : repeatRealizations w Q ⊆
            affineSolutions (fun _ : Unit => tupleRow w Q.2) (fun _ => 1) := by
          intro x hx
          rw [mem_affineSolutions]
          intro _
          rw [tupleRow_eval]
          exact (mem_filter.mp hx).2.2
        exact (card_le_card hSub).trans (by rw [single_count _ i 1 hi,Fintype.card_fin])
      refine (realizations_bound P _ (fun x hx => (mem_filter.mp hx).2.1)).trans ?_
      calc
        _ ≤ ((Fintype.card K:ℝ)^(Q.1.val-1))*((L:ℝ)*prob P)^Q.1.val := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (prob_nonneg P)) _)
          exact_mod_cast hCount
        _ ≤ _ := bnd _ Q.1.isLt (by have := i.isLt; omega)
    · push Not at hrow
      have hn : repeatRealizations w Q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have H := (mem_filter.mp hx).2.2
        change (∑ i,w i*x (Q.2 i))=1 at H
        rw [←tupleRow_eval w Q.2 x] at H
        simp [hrow] at H
      rw [prob_event_congr _ _ (fun s => by rw [hn])]
      have h0 : prob (fun s : Samples L K Ω =>
        ∃ x∈(∅ : Finset (Fin Q.1.val→K)),∀ z,present P s (x z))=0 := by
        simp [prob_eq_card]
      rwa [h0]
  · have H : (repeatEvent w P Q : Samples L K Ω→Prop) = fun _ => False := by
      funext s; simp [repeatEvent,hv]
    rw [prob_event_congr _ _ (fun s => by rw [congrFun H s])]
    have h0 : prob (fun _ : Samples L K Ω => False)=0 := by simp [prob_eq_card]
    rwa [h0]

theorem actual_repeat_to_pattern {h L : ℕ} (w : Fin h→K) (P : Ω→Prop)
    (s : Samples L K Ω) (a : Fin h→K)
    (hpa : ∀ i,present P s (a i)) (ha : eval w a=1) (hn : ¬Injective a) :
    ∃ Q : RepeatPatterns h,repeatEvent w P Q s := by
  classical
  let I := univ.image a
  let v := I.card
  have hv : v<h := by
    have H := card_image_le (s:=(univ : Finset (Fin h))) (f:=a)
    rw [card_univ,Fintype.card_fin] at H
    by_contra hn'
    have hc : I.card=h := by
      change v=h
      change v≤h at H
      omega
    apply hn
    have hh : ((univ : Finset (Fin h)).image a).card=(univ : Finset (Fin h)).card := by
      rw [card_univ,Fintype.card_fin]
      exact hc
    have hi := card_image_iff.mp hh
    exact fun i j he => hi (mem_univ i) (mem_univ j) he
  let E := (Fintype.equivFin ↥I).trans (finCongr (Fintype.card_coe I))
  let q : Fin h→Fin v := fun i => E ⟨a i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  let x : Fin v→K := fun z => (E.symm z).val
  have hx : ∀ i,x (q i)=a i := by intro i; simp [q,x]
  have hsurj : Surjective q := by
    intro z
    obtain ⟨i,_,hi⟩ := mem_image.mp (E.symm z).property
    refine ⟨i,E.symm.injective ?_⟩
    simp only [q,Equiv.symm_apply_apply]
    exact Subtype.ext hi
  let Q : RepeatPatterns h := ⟨⟨v,hv⟩,q⟩
  refine ⟨Q,hsurj,x,?_,?_⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ _,Subtype.val_injective.comp E.symm.injective,?_⟩
    have H : x ∘ q=a := funext hx
    change eval w (x ∘ q)=1
    rw [H,ha]
  · intro z
    obtain ⟨i,rfl⟩ := hsurj z
    rw [hx]
    exact hpa i

#print axioms repeat_event_bound
#print axioms actual_repeat_to_pattern
end
end NathansonComparison
