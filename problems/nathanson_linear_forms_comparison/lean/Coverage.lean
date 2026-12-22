module

public import problems.nathanson_linear_forms_comparison.lean.BadPattern

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
local instance coverageClassicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {K Ω : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype Ω] [Nonempty Ω]

def avoidingEdges {h : ℕ} (u : Fin h→K) (y : K) (U : Finset K) : Finset (Finset K) :=
  (edges u y univ).filter (fun S => Disjoint S U)

def coverEvent {h L : ℕ} (u : Fin h→K) (P : Ω→Prop) (y : K) (U : Finset K)
    (s : Samples L K Ω) : Prop :=
  ¬∃ S∈avoidingEdges u y U,∀ z∈S,present P s z

theorem prob_event_mono {T : Type*} [Fintype T]
    (P Q : T→Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ s,P s → Q s) : prob P≤prob Q := by
  apply expectation_mono
  intro s
  unfold indicator
  by_cases hp : P s
  · simp [hp,h s hp]
  · by_cases hq : Q s <;> simp [hp,hq]

/-- A one-round first- and second-moment bound gives an exponential
bound for failing to cover one target while avoiding a specified set. -/
theorem cover_event_bound {h L : ℕ} (u : Fin h→K) (P : Ω→Prop) [DecidablePred P]
    (y : K) (U : Finset K) (c : ℝ) (hc : 0≤c)
    (hmean : c≤∑ S∈avoidingEdges u y U,(prob P)^S.card)
    (hsecond : (∑ S∈avoidingEdges u y U,∑ T∈avoidingEdges u y U,
        (prob P)^(S∪T).card)≤3) :
    prob (coverEvent u P y U : Samples L K Ω→Prop) ≤ (1-c^2/3)^L := by
  classical
  let H := avoidingEdges u y U
  let X : (K→Ω)→ℝ := eventCount H (fun S (ω : K→Ω) => ∀ z∈S,P (ω z))
  have hX : ∀ ω,0≤X ω := by
    intro ω
    dsimp [X,eventCount]
    apply sum_nonneg
    intro i hi
    unfold indicator; split <;> norm_num
  have hm : c≤expectation X := by
    dsimp [X]
    rw [expectation_edges]
    exact hmean
  have hs : expectation (fun ω => (X ω)^2)≤3 := by
    dsimp [X]
    rw [expectation_edges_sq]
    exact hsecond
  have hp := second_moment_lower X hX c hc hm hs
  have hp1 := prob_le_one (fun ω => X ω>0)
  have he := prob_no_round_le (fun ω => X ω>0) L (c^2/3) hp hp1
  refine (prob_event_mono _ _ ?_).trans he
  intro s hf j hpos
  have h := (eventCount_pos_iff H (fun S (ω : K→Ω) => ∀ z∈S,P (ω z)) (s j)).mp hpos
  obtain ⟨S,hS,hsub⟩ := h
  exact hf ⟨S,hS,fun z hz => ⟨j,hsub z hz⟩⟩

/-- All subsets of size at most k are contained in the range of a k-tuple. -/
theorem cover_by_tuple (k : ℕ) (U : Finset K) (hU : U.card≤k) :
    ∃ a : Fin k→K,U⊆univ.image a := by
  classical
  let E := (Fintype.equivFin ↥U).trans (finCongr (Fintype.card_coe U))
  let a : Fin k→K := fun i =>
    if h : i.val<U.card then (E.symm ⟨i.val,h⟩).val else 0
  refine ⟨a,?_⟩
  intro z hz
  let j := E ⟨z,hz⟩
  let i : Fin k := ⟨j.val,j.isLt.trans_le hU⟩
  refine mem_image.mpr ⟨i,mem_univ _,?_⟩
  dsimp [a,i,j]
  simp

/-- An outcome avoiding all indexed cover failures supplies the deterministic
avoiding-edge hypothesis for deletion. -/
theorem cover_all_of_tuple_events {h r L : ℕ} (u : Fin h→K) (P : Ω→Prop)
    (s : Samples L K Ω)
    (hcover : ∀ y : K,∀ a : Fin (h*r)→K,¬coverEvent u P y (univ.image a) s) :
    ∀ y : K,∀ U : Finset K,U.card≤h*r →
      ∃ S∈edges u y (presentSet P s),Disjoint S U := by
  classical
  intro y U hU
  obtain ⟨a,ha⟩ := cover_by_tuple (h*r) U hU
  have H := hcover y a
  simp only [coverEvent,not_not] at H
  obtain ⟨S,hS,hsub⟩ := H
  have H' := mem_filter.mp hS
  refine ⟨S,?_,H'.2.mono_right ha⟩
  obtain ⟨x,hx,_,hy,hxe⟩ := (mem_edges u y univ S).mp H'.1
  refine (mem_edges u y _ S).mpr ⟨x,hx,?_,hy,hxe⟩
  intro i
  apply (mem_presentSet P s _).mpr
  exact hsub _ (hxe ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩)

#print axioms cover_event_bound
#print axioms cover_all_of_tuple_events
end
end NathansonComparison
