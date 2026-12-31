module
public import problems.erdos_sarkozy_divisor_constant.lean.Bernoulli
@[expose] public section

namespace ErdosSarkozySharp
open Finset
open scoped BigOperators

variable {α:Type*} [DecidableEq α]

noncomputable def expectation (P : Finset α) (w : α→ℝ) (F : Finset α→ℝ) : ℝ :=
  ∑ U∈P.powerset, F U * mass P U w

noncomputable def eventMass (P : Finset α) (w : α→ℝ) (G : Finset α→Prop) : ℝ := by
  classical
  exact ∑ U∈P.powerset.filter G,mass P U w

noncomputable def indicator (U : Finset α) (p : α) : ℝ := if p∈U then 1 else 0

theorem expectation_const (P : Finset α) (w : α→ℝ) (c:ℝ) :
    expectation P w (fun _=>c)=c := by
  rw [expectation,←mul_sum,mass_total,mul_one]

theorem expectation_add (P : Finset α) (w : α→ℝ) (f g : Finset α→ℝ) :
    expectation P w (fun U=>f U+g U)=expectation P w f+expectation P w g := by
  simp [expectation,add_mul,sum_add_distrib]

theorem expectation_sub (P : Finset α) (w : α→ℝ) (f g : Finset α→ℝ) :
    expectation P w (fun U=>f U-g U)=expectation P w f-expectation P w g := by
  simp [expectation,sub_mul,sum_sub_distrib]

theorem expectation_mul_const (P : Finset α) (w : α→ℝ) (f : Finset α→ℝ) (c:ℝ) :
    expectation P w (fun U=>c*f U)=c*expectation P w f := by
  simp [expectation,mul_assoc,mul_sum]

theorem expectation_sum {β:Type*} [DecidableEq β] (P : Finset α) (w : α→ℝ)
    (Q : Finset β) (f : β→Finset α→ℝ) :
    expectation P w (fun U=>∑ q∈Q, f q U)=∑ q∈Q, expectation P w (f q) := by
  classical
  unfold expectation
  simp only [sum_mul]
  rw [sum_comm]

theorem expectation_congr (P : Finset α) (w : α→ℝ) {f g : Finset α→ℝ}
    (h : ∀ U⊆P,f U=g U) : expectation P w f=expectation P w g := by
  unfold expectation
  apply sum_congr rfl
  intro U hU
  rw [h U (mem_powerset.mp hU)]

theorem expectation_indicator (P : Finset α) (w : α→ℝ) {p:α} (hp:p∈P) :
    expectation P w (fun U=>indicator U p)=w p := by
  classical
  unfold expectation indicator
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  simpa using mass_forced (P:=P) (F:={p}) (singleton_subset_iff.mpr hp) w

theorem expectation_indicator_pair (P : Finset α) (w : α→ℝ) {p q:α}
    (hp:p∈P) (hq:q∈P) (hne:p≠q) :
    expectation P w (fun U=>indicator U p * indicator U q)=w p*w q := by
  classical
  unfold expectation
  have h : ∀ U:Finset α, indicator U p * indicator U q * mass P U w =
      if ({p,q}:Finset α)⊆U then mass P U w else 0 := by
    intro U
    by_cases hp':p∈U <;> by_cases hq':q∈U <;>
      simp [indicator,hp',hq',insert_subset_iff]
  simp only [h,←sum_filter]
  have H := mass_forced (P:=P) (F:={p,q}) (insert_subset hp (singleton_subset_iff.mpr hq)) w
  rw [prod_insert (by simpa using hne),prod_singleton] at H
  exact H

theorem expectation_centered_pair (P : Finset α) (w : α→ℝ) {p q:α}
    (hp:p∈P) (hq:q∈P) (hne:p≠q) :
    expectation P w (fun U=>(indicator U p-w p)*(indicator U q-w q))=0 := by
  have h : ∀ U:Finset α,(indicator U p-w p)*(indicator U q-w q)=
      indicator U p*indicator U q-w q*indicator U p-w p*indicator U q+w p*w q := by
    intro U; ring
  simp only [h,expectation_add,expectation_sub,expectation_mul_const,
    expectation_indicator_pair P w hp hq hne,expectation_indicator P w hp,
    expectation_indicator P w hq,expectation_const]
  ring

theorem expectation_centered_sq (P : Finset α) (w : α→ℝ) {p:α} (hp:p∈P) :
    expectation P w (fun U=>(indicator U p-w p)^2)=w p*(1-w p) := by
  have h : ∀ U:Finset α,(indicator U p-w p)^2=
      indicator U p-(2*w p)*indicator U p+(w p)^2 := by
    intro U
    by_cases h:p∈U <;> simp [indicator,h]; ring
  simp only [h,expectation_add,expectation_sub,expectation_mul_const,
    expectation_indicator P w hp,expectation_const]
  ring

theorem expectation_selected_sum (P : Finset α) (w c : α→ℝ) :
    expectation P w (fun U=>∑ p∈U,c p)=∑ p∈P,c p*w p := by
  have h : ∀ U⊆P,(∑ p∈U,c p)=∑ p∈P,c p*indicator U p := by
    intro U hU
    classical
    unfold indicator
    simp only [mul_ite,mul_one,mul_zero,←sum_filter]
    have H : P.filter (fun p=>p∈U)=U := by
      ext p
      simp only [mem_filter]
      exact ⟨And.right,fun hp=>⟨hU hp,hp⟩⟩
    rw [H]
  rw [expectation_congr P w h,expectation_sum]
  apply sum_congr rfl
  intro p hp
  rw [expectation_mul_const,expectation_indicator P w hp]


theorem expectation_variance (P : Finset α) (w c : α→ℝ) :
    expectation P w (fun U=>((∑ p∈U,c p) - (∑ p∈P,c p*w p))^2)=
      ∑ p∈P,(c p)^2*w p*(1-w p) := by
  classical
  have h : ∀ U⊆P,((∑ p∈U,c p) - (∑ p∈P,c p*w p))^2=
      ∑ p∈P,∑ q∈P,c p*c q*((indicator U p-w p)*(indicator U q-w q)) := by
    intro U hU
    have H : (∑ p∈U,c p)=∑ p∈P,c p*indicator U p := by
      unfold indicator
      simp only [mul_ite,mul_one,mul_zero,←sum_filter]
      have H' : P.filter (fun p=>p∈U)=U := by
        ext p
        simp only [mem_filter]
        exact ⟨And.right,fun hp=>⟨hU hp,hp⟩⟩
      rw [H']
    rw [H,←sum_sub_distrib]
    simp only [←mul_sub,pow_two,sum_mul_sum]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    ring
  rw [expectation_congr P w h,expectation_sum]
  apply sum_congr rfl
  intro p hp
  rw [expectation_sum]
  simp only [expectation_mul_const]
  calc
    _ = c p*c p*expectation P w (fun U=>(indicator U p-w p)*(indicator U p-w p)) := by
      apply sum_eq_single p
      · intro q hq hne
        rw [expectation_centered_pair P w hp hq hne.symm,mul_zero]
      · exact fun H=>(H hp).elim
    _ = _ := by
      rw [show (fun U=>(indicator U p-w p)*(indicator U p-w p))=
        (fun U=>(indicator U p-w p)^2) by funext U; ring,expectation_centered_sq P w hp]
      ring

theorem variance_le (P : Finset α) (w c : α→ℝ)
    (hw : ∀ p∈P,0≤w p ∧ w p≤1) :
    expectation P w (fun U=>((∑ p∈U,c p) - (∑ p∈P,c p*w p))^2)≤∑ p∈P,(c p)^2*w p := by
  rw [expectation_variance]
  apply sum_le_sum
  intro p hp
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hw p hp).1) (by linarith [(hw p hp).1])

theorem eventMass_compl (P : Finset α) (w : α→ℝ) (G : Finset α→Prop) :
    eventMass P w G+eventMass P w (fun U=>¬G U)=1 := by
  classical
  unfold eventMass
  rw [sum_filter_add_sum_filter_not,mass_total]

theorem eventMass_mono (P : Finset α) (w : α→ℝ) {G H : Finset α→Prop}
    (hw : ∀ p∈P,0≤w p ∧ w p≤1) (hGH : ∀ U⊆P,G U→H U) :
    eventMass P w G≤eventMass P w H := by
  classical
  unfold eventMass
  exact sum_le_sum_of_subset_of_nonneg (by
    intro U hU
    exact mem_filter.mpr ⟨(mem_filter.mp hU).1,hGH U (mem_powerset.mp (mem_filter.mp hU).1) (mem_filter.mp hU).2⟩)
    (fun U hU _=>mass_nonneg (mem_powerset.mp (mem_filter.mp hU).1) hw)

theorem eventMass_union_le (P : Finset α) (w : α→ℝ) (G H : Finset α→Prop)
    (hw : ∀ p∈P,0≤w p ∧ w p≤1) :
    eventMass P w (fun U=>G U∨H U)≤eventMass P w G+eventMass P w H := by
  classical
  unfold eventMass
  simp only [sum_filter]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro U hU
  have H0 := mass_nonneg (mem_powerset.mp hU) hw
  by_cases hG:G U <;> by_cases hH:H U <;> simp [hG,hH]; linarith

theorem eventMass_markov (P : Finset α) (w : α→ℝ) (F : Finset α→ℝ) {b:ℝ}
    (hw : ∀ p∈P,0≤w p ∧ w p≤1) (hF : ∀ U⊆P,0≤F U) (hb : 0<b) :
    eventMass P w (fun U=>b≤F U)≤expectation P w F/b := by
  classical
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm,eventMass,mul_sum,expectation]
  calc
    _ ≤∑ U∈P.powerset.filter (fun U=>b≤F U),F U*mass P U w := by
      apply sum_le_sum
      intro U hU
      exact mul_le_mul_of_nonneg_right (mem_filter.mp hU).2
        (mass_nonneg (mem_powerset.mp (mem_filter.mp hU).1) hw)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun U hU _=>
      mul_nonneg (hF U (mem_powerset.mp hU)) (mass_nonneg (mem_powerset.mp hU) hw))

theorem eventMass_chebyshev (P : Finset α) (w c : α→ℝ) {b:ℝ}
    (hw : ∀ p∈P,0≤w p ∧ w p≤1) (hb : 0<b) :
    eventMass P w (fun U=>b≤|(∑ p∈U,c p)-(∑ p∈P,c p*w p)|)≤
      (∑ p∈P,(c p)^2*w p)/b^2 := by
  let F : Finset α→ℝ := fun U=>((∑ p∈U,c p)-(∑ p∈P,c p*w p))^2
  have H := eventMass_mono P w (G:=fun U=>b≤|(∑ p∈U,c p)-(∑ p∈P,c p*w p)|) hw (fun U _ h=>show b^2≤F U by
    dsimp [F]
    have J := pow_le_pow_left₀ hb.le h 2
    simpa [sq_abs] using J)
  exact H.trans ((eventMass_markov P w F hw (fun U _=>sq_nonneg _) (by positivity)).trans
    (div_le_div_of_nonneg_right (variance_le P w c hw) (sq_nonneg b)))

#print axioms expectation_variance
#print axioms eventMass_chebyshev
end ErdosSarkozySharp
