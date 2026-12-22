module

public import problems.nathanson_linear_forms_comparison.lean.GoodUnionAlt

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000
set_option maxRecDepth 2000
local instance finiteBudgetClassicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {K Ω : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype Ω] [Nonempty Ω]

/-- Finite-field conclusion from explicit numerical first/second-moment
and pattern budgets. All events are on the same product sample space. -/
theorem finite_local_from_budgets {h r L : ℕ} (hh : 0<h)
    (u w : Fin h→K) (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : K), ¬ ∀ i,w i=c*u (e i))
    (P : Ω→Prop) [DecidablePred P]
    (c rb pb : ℝ) (hc : 0≤c) (hrb : 0≤rb) (hpb : 0≤pb)
    (hmean : ∀ y : K,∀ U : Finset K,U.card≤h*r →
        c≤∑ S∈avoidingEdges u y U,(prob P)^S.card)
    (hsecond : ∀ y : K,∀ U : Finset K,U.card≤h*r →
        (∑ S∈avoidingEdges u y U,∑ T∈avoidingEdges u y U,
        (prob P)^(S∪T).card)≤3)
    (hrepeat : ∀ v : ℕ,v<h → 0<v →
      ((Fintype.card K:ℝ)^(v-1))*((L:ℝ)*prob P)^v≤rb)
    (hpattern : ∀ v R : ℕ,v≤2*r*h → R≤v → v+r≤h*R →
      ((Fintype.card K:ℝ)^(v-R))*((L:ℝ)*prob P)^v≤pb)
    (hbudget : (Fintype.card K:ℝ)^(h*r+1)*(1-c^2/3)^L +
        (Fintype.card (RepeatPatterns h):ℝ)*rb +
        (Fintype.card K:ℝ)*(Fintype.card (Patterns h r):ℝ)*pb < 1) :
    ∃ B : Finset K,
      (∀ y : K,∃ x : Fin h→K,(∀ i,x i∈B) ∧ eval u x=y) ∧
      ¬∃ x : Fin h→K,(∀ i,x i∈B) ∧ eval w x=1 := by
  classical
  let C : (K × (Fin (h*r)→K))→Samples L K Ω→Prop :=
    fun z => coverEvent u P z.1 (univ.image z.2)
  let R : RepeatPatterns h→Samples L K Ω→Prop := repeatEvent w P
  let W : K × Patterns h r→Samples L K Ω→Prop :=
    fun z => patternEvent u w P z.1 z.2
  have HC : ∀ z,prob (C z)≤(1-c^2/3)^L := by
    intro z
    have huCard : ((univ : Finset (Fin (h*r))).image z.2).card≤h*r :=
      card_image_le.trans (by simp)
    exact cover_event_bound u P z.1 _ c hc (hmean _ _ huCard) (hsecond _ _ huCard)
  have HR : ∀ z,prob (R z)≤rb := fun z => repeat_event_bound w P z rb hrb hrepeat
  have HW : ∀ z,prob (W z)≤pb := fun z =>
    pattern_event_bound hh u w hu hw hn P z.1 z.2 pb hpb hpattern
  have hcCard : Fintype.card (K×(Fin (h*r)→K)) = (Fintype.card K)^(h*r+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ,mul_comm]
  have Hbud : (Fintype.card (K×(Fin (h*r)→K)):ℝ)*(1-c^2/3)^L +
      (Fintype.card (RepeatPatterns h):ℝ)*rb+
      (Fintype.card (K×Patterns h r):ℝ)*pb<1 := by
    rw [hcCard,Nat.cast_pow,Fintype.card_prod,Nat.cast_mul]
    exact hbudget
  obtain ⟨s,hc',hr',hw'⟩ := three_family_good_alt
    C R W ((1-c^2/3)^L) rb pb HC HR HW Hbud
  exact local_from_good_sample u w P s (fun y a => hc' (y,a)) hr' (fun y Q => hw' (y,Q))

#print axioms finite_local_from_budgets
end
end NathansonComparison
