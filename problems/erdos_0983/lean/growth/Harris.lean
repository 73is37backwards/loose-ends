module
public import problems.erdos_0983.lean.growth.Bernoulli
public import Mathlib.Combinatorics.SetFamily.FourFunctions
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators FinsetFamily

noncomputable def eventMass {α : Type*} [DecidableEq α] (P : Finset α)
    (w : α → ℝ) (A : Finset α → Prop) : ℝ :=
  by classical exact ∑ U ∈ P.powerset.filter A, mass P U w

theorem eventMass_eq {α : Type*} [DecidableEq α] (P : Finset α)
    (w : α → ℝ) (A : Finset α → Prop) [DecidablePred A] :
    eventMass P w A = ∑ U ∈ P.powerset.filter A, mass P U w := by
  classical
  unfold eventMass
  congr 1
  ext U
  simp

theorem mass_modular {α : Type*} [DecidableEq α] (P U V : Finset α)
    (w : α → ℝ) :
    mass P U w * mass P V w = mass P (U ∩ V) w * mass P (U ∪ V) w := by
  have H := Finset.prod_union_inter (f:=w) (s₁:=U) (s₂:=V)
  have J := Finset.prod_union_inter (f:=fun p => 1-w p) (s₁:=P\U) (s₂:=P\V)
  have h₁ : (P\U)∪(P\V) = P\(U∩V) := by ext p; simp; tauto
  have h₂ : (P\U)∩(P\V) = P\(U∪V) := by ext p; simp; tauto
  rw [h₁,h₂] at J
  unfold mass
  rw [mul_mul_mul_comm,← H,← J]
  ring

theorem eventMass_nonneg {α : Type*} [DecidableEq α] {P : Finset α}
    {w : α → ℝ} (A : Finset α → Prop)
    (hw : ∀ p∈P, 0≤w p ∧ w p≤1) : 0≤eventMass P w A := by
  classical
  unfold eventMass
  exact sum_nonneg (fun U hU => mass_nonneg (mem_powerset.mp (mem_filter.mp hU).1) hw)

theorem eventMass_mono {α : Type*} [DecidableEq α] {P : Finset α}
    {w : α → ℝ} {A B : Finset α → Prop}
    (hw : ∀ p∈P, 0≤w p ∧ w p≤1) (h : ∀ U⊆P, A U → B U) :
    eventMass P w A ≤ eventMass P w B := by
  classical
  unfold eventMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro U hU
    exact mem_filter.mpr ⟨(mem_filter.mp hU).1,h U (mem_powerset.mp (mem_filter.mp hU).1) (mem_filter.mp hU).2⟩
  · exact fun U hU _ => mass_nonneg (mem_powerset.mp (mem_filter.mp hU).1) hw

theorem eventMass_harris {α : Type*} [DecidableEq α] (P : Finset α)
    (w : α → ℝ) (A B : Finset α → Prop)
    (hw : ∀ p∈P, 0≤w p ∧ w p≤1)
    (hA : ∀ {U V}, U⊆V → A V → A U)
    (hB : ∀ {U V}, U⊆V → B V → B U) :
    eventMass P w A * eventMass P w B ≤ eventMass P w (fun U => A U ∧ B U) := by
  classical
  let a := P.powerset.filter A
  let b := P.powerset.filter B
  let f : Finset α → ℝ := fun U => if U⊆P then mass P U w else 0
  have hf : 0≤f := fun U => by
    by_cases h : U⊆P
    · simpa [f,h] using mass_nonneg h hw
    · simp [f,h]
  have ha : a ⊆ P.powerset := filter_subset _ _
  have hb : b ⊆ P.powerset := filter_subset _ _
  have hh : ∀ ⦃U⦄, U⊆P → ∀ ⦃V⦄, V⊆P →
      f U * f V ≤ f (U∩V) * f (U∪V) := by
    intro U hu V hv
    have H : U∩V⊆P := inter_subset_left.trans hu
    have J : U∪V⊆P := union_subset hu hv
    simpa [f,hu,hv,H,J] using (mass_modular P U V w).le
  have H := P.four_functions_theorem hf hf hf hf hh ha hb
  have hinf : a ⊼ b ⊆ P.powerset.filter (fun U => A U ∧ B U) := by
    intro U hU
    obtain ⟨V,hV,W,hW,rfl⟩ := mem_infs.mp hU
    exact mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp (ha hV))),
      hA inter_subset_left (mem_filter.mp hV).2,hB inter_subset_right (mem_filter.mp hW).2⟩
  have hsup : a ⊻ b ⊆ P.powerset := by
    intro U hU
    obtain ⟨V,hV,W,hW,rfl⟩ := mem_sups.mp hU
    exact mem_powerset.mpr (union_subset (mem_powerset.mp (ha hV)) (mem_powerset.mp (hb hW)))
  have eqsum (s : Finset (Finset α)) (hs : s⊆P.powerset) :
      ∑ U∈s,f U = ∑ U∈s,mass P U w := by
    apply sum_congr rfl
    intro U hU
    simp [f,mem_powerset.mp (hs hU)]
  rw [eqsum a ha,eqsum b hb,eqsum (a⊼b) (hinf.trans (filter_subset _ _)),eqsum (a⊻b) hsup] at H
  have hi := sum_le_sum_of_subset_of_nonneg hinf (fun U hU _ =>
    mass_nonneg (mem_powerset.mp (mem_filter.mp hU).1) hw)
  have hs := sum_le_sum_of_subset_of_nonneg hsup (fun U hU _ =>
    mass_nonneg (mem_powerset.mp hU) hw)
  rw [mass_total] at hs
  have h₀ : 0≤∑ U∈a⊻b,mass P U w :=
    sum_nonneg (fun U hU => mass_nonneg (mem_powerset.mp (hsup hU)) hw)
  have h₁ := mul_le_mul hi hs h₀ (sum_nonneg (fun U hU => mass_nonneg (mem_powerset.mp (mem_filter.mp hU).1) hw))
  rw [mul_one] at h₁
  rw [eventMass_eq,eventMass_eq,eventMass_eq]
  exact H.trans h₁

theorem eventMass_forced_eq {α : Type*} [DecidableEq α] {P F : Finset α}
    (hF : F⊆P) (w : α → ℝ) (E : Finset α → Prop) :
    eventMass P w (fun U => F⊆U ∧ E U) =
      (∏ p∈F,w p) * eventMass (P\F) w (fun V => E (F∪V)) := by
  classical
  rw [eventMass_eq,eventMass_eq]
  have H : P.powerset.filter (fun U => F⊆U ∧ E U) =
      ((P\F).powerset.filter (fun V => E (F∪V))).image (fun V => F∪V) := by
    ext U
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨hu,hf,he⟩
      have hh := (mem_filter.mpr ⟨hu,hf⟩ : U∈P.powerset.filter (fun U=>F⊆U))
      rw [filter_powerset_eq_image hF] at hh
      obtain ⟨V,hV,rfl⟩ := mem_image.mp hh
      exact ⟨V,⟨hV,he⟩,rfl⟩
    · rintro ⟨V,⟨hV,he⟩,rfl⟩
      exact ⟨mem_powerset.mpr (union_subset hF ((mem_powerset.mp hV).trans sdiff_subset)),
        subset_union_left,he⟩
  rw [H,sum_image ((union_left_inj_on P F).mono (by intro V hV; exact (mem_filter.mp hV).1)),mul_sum]
  apply sum_congr rfl
  intro V hV
  exact mass_union hF (mem_powerset.mp (mem_filter.mp hV).1) w

theorem eventMass_half_cap {α : Type*} [DecidableEq α] {P : Finset α}
    {w : α → ℝ} {cap : ℕ} (hcap : 0<cap)
    (hw : ∀ p∈P,0≤w p ∧ w p≤1)
    (hsmall : ∑ p∈P,w p ≤ (cap:ℝ)/4) :
    (1/2:ℝ) ≤ eventMass P w (fun V => (V.card:ℝ)≤(cap:ℝ)/2) := by
  classical
  let good := P.powerset.filter (fun V => (V.card:ℝ) ≤ (cap:ℝ)/2)
  let bad := P.powerset.filter (fun V => ¬ (V.card:ℝ) ≤ (cap:ℝ)/2)
  have hc : (0:ℝ)<cap := by exact_mod_cast hcap
  have hsplit : (∑ V∈good,mass P V w) + ∑ V∈bad,mass P V w = 1 := by
    rw [show good = P.powerset.filter (fun V => (V.card:ℝ) ≤ (cap:ℝ)/2) by rfl,
      show bad = P.powerset.filter (fun V => ¬ (V.card:ℝ) ≤ (cap:ℝ)/2) by rfl,
      sum_filter_add_sum_filter_not,mass_total]
  have hbad : (cap:ℝ)/2 * (∑ V∈bad,mass P V w) ≤ (cap:ℝ)/4 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ V∈bad,(V.card:ℝ)*mass P V w := by
        apply sum_le_sum
        intro V hV
        have hV' := mem_filter.mp hV
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hV'.2)
          (mass_nonneg (mem_powerset.mp hV'.1) hw)
      _ ≤ ∑ V∈P.powerset,(V.card:ℝ)*mass P V w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun V hV _ =>
          mul_nonneg (by positivity) (mass_nonneg (mem_powerset.mp hV) hw))
      _ = ∑ p∈P,w p := mass_card_expectation P w
      _ ≤ _ := hsmall
  have hbad2 : ∑ V∈bad,mass P V w ≤ 1/2 := by
    by_contra! h
    have H := mul_lt_mul_of_pos_left h (show 0<(cap:ℝ)/2 by positivity)
    linarith
  change (1/2:ℝ) ≤ ∑ V∈good,mass P V w
  linarith

theorem mass_forced_downward_cap {α : Type*} [DecidableEq α] {P F : Finset α}
    {w : α → ℝ} {cap : ℕ} (E : Finset α → Prop)
    (hcap : 0<cap) (hF : F⊆P)
    (hw : ∀ p∈P,0≤w p ∧ w p≤1)
    (hFsmall : (F.card:ℝ)≤(cap:ℝ)/2)
    (hsmall : ∑ p∈P,w p≤(cap:ℝ)/4)
    (hE : ∀ {U V}, U⊆V → E V → E U) :
    (1/2:ℝ)*eventMass P w (fun U=>F⊆U ∧ E U) ≤
      eventMass P w (fun U=>F⊆U ∧ E U ∧ U.card≤cap) := by
  classical
  let Q := P\F
  have hwQ : ∀ p∈Q,0≤w p ∧ w p≤1 := fun p hp => hw p (mem_sdiff.mp hp).1
  have hsQ : ∑ p∈Q,w p≤(cap:ℝ)/4 :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ => (hw p hp).1)).trans hsmall
  have hgood := eventMass_half_cap hcap hwQ hsQ
  have hA : ∀ {U V : Finset α}, U⊆V → E (F∪V) → E (F∪U) :=
    fun h => hE (union_subset_union_right h)
  have hB : ∀ {U V : Finset α}, U⊆V → (V.card:ℝ)≤(cap:ℝ)/2 → (U.card:ℝ)≤(cap:ℝ)/2 :=
    fun {U V} h hv => (show (U.card:ℝ)≤V.card by exact_mod_cast card_le_card h).trans hv
  have hH := eventMass_harris Q w (fun V => E (F∪V))
    (fun V => (V.card:ℝ)≤(cap:ℝ)/2) hwQ hA hB
  have hmono : eventMass Q w (fun V=>E (F∪V) ∧ (V.card:ℝ)≤(cap:ℝ)/2) ≤
      eventMass Q w (fun V=>E (F∪V) ∧ (F∪V).card≤cap) := by
    apply eventMass_mono hwQ
    intro V _ hV
    refine ⟨hV.1,?_⟩
    have H : ((F∪V).card:ℝ)≤(F.card:ℝ)+(V.card:ℝ) := by
      exact_mod_cast card_union_le F V
    exact_mod_cast (show ((F∪V).card:ℝ)≤cap by linarith [hV.2])
  have hprod : 0≤∏ p∈F,w p := prod_nonneg (fun p hp => (hw p (hF hp)).1)
  rw [eventMass_forced_eq hF, eventMass_forced_eq hF]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hprod
  rw [mul_comm (1/2:ℝ)]
  exact (mul_le_mul_of_nonneg_left hgood (eventMass_nonneg _ hwQ)).trans (hH.trans hmono)

#print axioms eventMass_harris
#print axioms mass_forced_downward_cap

end Erdos983Intermediate.Growth
