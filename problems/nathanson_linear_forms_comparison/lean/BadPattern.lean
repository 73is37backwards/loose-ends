module

public import problems.nathanson_linear_forms_comparison.lean.PatternCount
public import problems.nathanson_linear_forms_comparison.lean.Deletion
public import problems.nathanson_linear_forms_comparison.lean.Probability

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1000
local instance badPatternClassicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable {K Ω : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype Ω] [Nonempty Ω]

abbrev Samples (L : ℕ) (K Ω : Type*) := Fin L→K→Ω

def present {L : ℕ} (P : Ω→Prop) (s : Samples L K Ω) (z : K) : Prop :=
  ∃ t,P (s t z)

def presentSet {L : ℕ} (P : Ω→Prop) (s : Samples L K Ω) : Finset K := by
  classical
  exact univ.filter (present P s)

@[simp] theorem mem_presentSet {L : ℕ} (P : Ω→Prop) (s : Samples L K Ω) (z : K) :
    z∈presentSet P s ↔ present P s z := by
  classical
  simp [presentSet]

theorem prob_event_congr {T : Type*} [Fintype T]
    (P Q : T→Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ s,P s ↔ Q s) : prob P=prob Q := by
  rw [prob_eq_card,prob_eq_card]
  have he : univ.filter P=univ.filter Q := by ext s; simp [h s]
  rw [he]

/-- Probability of the presence of all labels of one injective realization. -/
theorem realizations_bound {v L : ℕ} (P : Ω→Prop) [DecidablePred P]
    (T : Finset (Fin v→K)) (hinj : ∀ x∈T,Injective x) :
    prob (fun s : Samples L K Ω => ∃ x∈T,∀ z,present P s (x z)) ≤
      (T.card : ℝ)*((L : ℝ)*prob P)^v := by
  classical
  have H := prob_exists_le (fun x : ↥T => fun s : Samples L K Ω =>
    ∀ z,present P s (x.val z))
  have he : (fun s : Samples L K Ω => ∃ x∈T,∀ z,present P s (x z)) =
      (fun s : Samples L K Ω => ∃ x : ↥T,∀ z,present P s (x.val z)) := by
    funext s
    exact propext ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩,fun ⟨x,h⟩ => ⟨x,x.property,h⟩⟩
  rw [prob_event_congr _ _ (fun s => by rw [congrFun he s])]
  refine H.trans ?_
  have hterm : ∀ x : ↥T,prob (fun s : Samples L K Ω => ∀ z,present P s (x.val z))
      ≤ ((L : ℝ)*prob P)^v := by
    intro x
    have Hx := prob_union_contains_le P L ((univ : Finset (Fin v)).image x.val)
    rw [card_image_of_injective _ (hinj x x.property),card_univ,Fintype.card_fin] at Hx
    have hp : (fun s : Samples L K Ω => ∀ z,present P s (x.val z)) =
        (fun s : Samples L K Ω => ∀ z∈(univ : Finset (Fin v)).image x.val,
          ∃ t,P (s t z)) := by
      funext s
      apply propext
      constructor
      · intro h z hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact h i
      · intro h i
        exact h (x.val i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    rw [prob_event_congr _ _ (fun s => by rw [congrFun hp s])]
    exact Hx
  calc
    _ ≤ ∑ _ : ↥T, ((L : ℝ)*prob P)^v := sum_le_sum (fun x _ => hterm x)
    _ = _ := by simp

/-- All abstract witness patterns of the prescribed number of slots. -/
abbrev Patterns (h r : ℕ) :=
  Σ v : Fin (2*r*h+1), (Fin r→Fin h→Fin v.val) × (Fin r→Fin h→Fin v.val)

def validPattern {h r : ℕ} (Q : Patterns h r) : Prop :=
  (∀ j,Injective (Q.2.1 j)) ∧ (∀ j,Injective (Q.2.2 j)) ∧
  (∀ j j',j≠j' → Disjoint (Set.range (Q.2.1 j)) (Set.range (Q.2.1 j'))) ∧
  (∀ j,∃ i i',Q.2.1 j i=Q.2.2 j i') ∧
  (∀ z,∃ j i,Q.2.1 j i=z ∨ Q.2.2 j i=z)

def patternRealizations {h r : ℕ} (u w : Fin h→K) (y : K) (Q : Patterns h r) :
    Finset (Fin Q.1.val→K) := by
  classical
  exact univ.filter (fun x => Injective x ∧
    (∀ j,eval u (x ∘ Q.2.1 j)=y) ∧ (∀ j,eval w (x ∘ Q.2.2 j)=1))

def patternEvent {h r L : ℕ} (u w : Fin h→K) (P : Ω→Prop)
    (y : K) (Q : Patterns h r) (s : Samples L K Ω) : Prop :=
  validPattern Q ∧ ∃ x∈patternRealizations u w y Q,∀ z,present P s (x z)

theorem pattern_event_bound {h r L : ℕ} (hh : 0<h)
    (u w : Fin h→K) (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : K), ¬ ∀ i,w i=c*u (e i))
    (P : Ω→Prop) [DecidablePred P] (y : K) (Q : Patterns h r)
    (bndVal : ℝ) (hbndNonneg : 0≤bndVal)
    (bnd : ∀ v R : ℕ, v≤2*r*h → R≤v → v+r≤h*R →
      ((Fintype.card K:ℝ)^(v-R))*((L:ℝ)*prob P)^v ≤  bndVal)
    : prob (patternEvent u w P y Q : Samples L K Ω→Prop) ≤ bndVal := by
  classical
  by_cases hv : validPattern Q
  · obtain ⟨ha,hb,hd,ht,hc⟩ := hv
    let A : Fin r ⊕ Fin r→Fin Q.1.val→K :=
      Sum.elim (fun j => tupleRow u (Q.2.1 j)) (fun j => tupleRow w (Q.2.2 j))
    let R := Module.finrank K (Submodule.span K (Set.range A))
    have HR := witness_pattern_count hh u w hu hw hn Q.2.1 Q.2.2 ha hb hd ht hc y
    have Hcount : (patternRealizations u w y Q).card ≤ (Fintype.card K)^(Q.1.val-R) := by
      simpa [patternRealizations,eval,Function.comp_def,A,R] using HR.1
    have Hrank : Q.1.val+r≤h*R := by simpa [A,R] using HR.2
    have hR : R≤Q.1.val := by
      dsimp [R]
      have h := Submodule.finrank_le (Submodule.span K (Set.range A))
      simpa [Module.finrank_fintype_fun_eq_card] using h
    have hpr : (patternEvent u w P y Q : Samples L K Ω→Prop) =
        (fun s => ∃ x∈patternRealizations u w y Q,∀ z,present P s (x z)) := by
      funext s
      simp only [patternEvent,show validPattern Q from ⟨ha,hb,hd,ht,hc⟩,true_and]
    rw [prob_event_congr _ _ (fun s => by rw [congrFun hpr s])]
    refine (realizations_bound P _ (fun x hx => ((mem_filter.mp hx).2).1)).trans ?_
    have hnon := pow_nonneg (mul_nonneg (Nat.cast_nonneg L) (prob_nonneg P)) Q.1.val
    calc
      _ ≤ ((Fintype.card K:ℝ)^(Q.1.val-R))*((L:ℝ)*prob P)^Q.1.val := by
        apply mul_le_mul_of_nonneg_right _ hnon
        exact_mod_cast Hcount
      _ ≤ _ := bnd _ _ (by have := Q.1.isLt; omega) hR Hrank
  · have H : (patternEvent u w P y Q : Samples L K Ω→Prop) = fun _ => False := by
      funext s; simp [patternEvent,hv]
    rw [prob_event_congr _ _ (fun s => by rw [congrFun H s])]
    have h0 : prob (fun _ : Samples L K Ω => False)=0 := by simp [prob_eq_card]
    rw [h0]
    -- A nonnegative budget is supplied separately if no valid pattern exists.
    exact hbndNonneg

/-- A real matching of touched supports yields a valid abstract pattern event. -/
theorem actual_to_pattern {h r L : ℕ} (u w : Fin h→K) (P : Ω→Prop)
    (s : Samples L K Ω) (y : K) (a b : Fin r→Fin h→K)
    (ha : ∀ j,Injective (a j)) (hb : ∀ j,Injective (b j))
    (hpa : ∀ j i,present P s (a j i)) (hpb : ∀ j i,present P s (b j i))
    (hay : ∀ j,eval u (a j)=y) (hb1 : ∀ j,eval w (b j)=1)
    (hd : ∀ j j',j≠j' → Disjoint (Set.range (a j)) (Set.range (a j')))
    (ht : ∀ j,∃ i i',a j i=b j i') :
    ∃ Q : Patterns h r,patternEvent u w P y Q s := by
  classical
  obtain ⟨v,av,bv,x,hv,hx,hxa,hxb,hcover⟩ := encode_pattern a b
  let Q : Patterns h r := ⟨⟨v,by omega⟩,av,bv⟩
  have hia : ∀ j,Injective (av j) := by
    intro j i i' he
    apply ha j
    rw [←hxa j i,←hxa j i',he]
  have hib : ∀ j,Injective (bv j) := by
    intro j i i' he
    apply hb j
    rw [←hxb j i,←hxb j i',he]
  have hid : ∀ j j',j≠j' → Disjoint (Set.range (av j)) (Set.range (av j')) := by
    intro j j' hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi⟩ := hz
    obtain ⟨i',hi'⟩ := hz'
    exact (Set.disjoint_left.mp (hd j j' hne)
      ⟨i,by rw [←hxa,hi]⟩) ⟨i',by rw [←hxa,hi']⟩
  have hit : ∀ j,∃ i i',av j i=bv j i' := by
    intro j
    obtain ⟨i,i',he⟩ := ht j
    exact ⟨i,i',hx (by rw [hxa,hxb,he])⟩
  refine ⟨Q,⟨hia,hib,hid,hit,hcover⟩,x,?_,?_⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ _,hx,?_,?_⟩
    · intro j
      have hEq : x ∘ av j=a j := funext (hxa j)
      exact hEq ▸ hay j
    · intro j
      have hEq : x ∘ bv j=b j := funext (hxb j)
      exact hEq ▸ hb1 j
  · intro z
    obtain ⟨j,i,he|he⟩ := hcover z
    · rw [←he,hxa]; exact hpa j i
    · rw [←he,hxb]; exact hpb j i

#print axioms pattern_event_bound
#print axioms actual_to_pattern
end
end NathansonComparison
