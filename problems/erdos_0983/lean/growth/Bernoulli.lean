module
public import problems.erdos_0983.lean.Core
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

noncomputable def mass {α : Type*} [DecidableEq α] (P U : Finset α) (w : α → ℝ) : ℝ :=
  (∏ p ∈ U, w p) * ∏ p ∈ P \ U, (1 - w p)

theorem mass_nonneg {α : Type*} [DecidableEq α] {P U : Finset α} {w : α → ℝ}
    (hU : U ⊆ P) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    0 ≤ mass P U w := by
  apply mul_nonneg
  · exact prod_nonneg (fun p hp => (hw p (hU hp)).1)
  · exact prod_nonneg (fun p hp => sub_nonneg.mpr (hw p (mem_sdiff.mp hp).1).2)

theorem mass_total {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ) :
    ∑ U ∈ P.powerset, mass P U w = 1 := by
  unfold mass
  rw [← Finset.prod_add w (fun p => 1-w p) P]
  simp

theorem mass_union {α : Type*} [DecidableEq α] {P F V : Finset α}
    (_hF : F ⊆ P) (hV : V ⊆ P \ F) (w : α → ℝ) :
    mass P (F ∪ V) w = (∏ p ∈ F, w p) * mass (P \ F) V w := by
  have hd : Disjoint F V := Finset.disjoint_left.mpr
    (fun p hp hq => (Finset.mem_sdiff.mp (hV hq)).2 hp)
  unfold mass
  rw [Finset.prod_union hd]
  have hdiff : P \ (F ∪ V) = (P \ F) \ V := by
    ext p
    simp only [mem_sdiff,mem_union]
    aesop
  rw [hdiff]
  ring

theorem filter_powerset_eq_image {α : Type*} [DecidableEq α] {P F : Finset α}
    (hF : F ⊆ P) :
    P.powerset.filter (fun U => F ⊆ U) =
      (P \ F).powerset.image (fun V => F ∪ V) := by
  ext U
  simp only [mem_filter,mem_powerset,mem_image]
  constructor
  · rintro ⟨hU,hFU⟩
    refine ⟨U \ F, ?_, ?_⟩
    · intro p hp
      exact mem_sdiff.mpr ⟨hU (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩
    · ext p
      simp only [mem_union,mem_sdiff]
      constructor
      · rintro (hp|⟨hp,_⟩)
        · exact hFU hp
        · exact hp
      · intro hp
        by_cases hf : p ∈ F
        · exact Or.inl hf
        · exact Or.inr ⟨hp,hf⟩
  · rintro ⟨V,hV,rfl⟩
    exact ⟨union_subset hF (fun p hp => (mem_sdiff.mp (hV hp)).1),subset_union_left⟩

theorem union_left_inj_on {α : Type*} [DecidableEq α] (P F : Finset α) :
    Set.InjOn (fun V : Finset α => F ∪ V) ↑((P \ F).powerset) := by
  intro V hV W hW hEq
  change F ∪ V = F ∪ W at hEq
  have hV' := mem_powerset.mp hV
  have hW' := mem_powerset.mp hW
  ext p
  constructor
  · intro hp
    have H : p ∈ F ∪ W := hEq ▸ mem_union.mpr (Or.inr hp)
    exact (mem_union.mp H).resolve_left (mem_sdiff.mp (hV' hp)).2
  · intro hp
    have H : p ∈ F ∪ V := hEq.symm ▸ mem_union.mpr (Or.inr hp)
    exact (mem_union.mp H).resolve_left (mem_sdiff.mp (hW' hp)).2

theorem mass_forced {α : Type*} [DecidableEq α] {P F : Finset α}
    (hF : F ⊆ P) (w : α → ℝ) :
    ∑ U ∈ P.powerset.filter (fun U => F ⊆ U), mass P U w = ∏ p ∈ F, w p := by
  rw [filter_powerset_eq_image hF, sum_image (union_left_inj_on P F)]
  calc
    _ = ∑ V ∈ (P \ F).powerset, (∏ p ∈ F, w p) * mass (P \ F) V w := by
      apply sum_congr rfl
      intro V hV
      exact mass_union hF (mem_powerset.mp hV) w
    _ = _ := by rw [← mul_sum,mass_total,mul_one]

theorem mass_card_expectation {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ) :
    ∑ U ∈ P.powerset, (U.card : ℝ) * mass P U w = ∑ p ∈ P, w p := by
  classical
  calc
    _ = ∑ U ∈ P.powerset, ∑ p ∈ P, if p ∈ U then mass P U w else 0 := by
      apply sum_congr rfl
      intro U hU
      rw [← sum_filter]
      have heq : P.filter (fun p => p ∈ U) = U := by
        ext p
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_powerset.mp hU h,h⟩⟩
      rw [heq,sum_const,nsmul_eq_mul]
    _ = ∑ p ∈ P, ∑ U ∈ P.powerset.filter (fun U => p ∈ U), mass P U w := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [sum_filter]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      simpa using mass_forced (P:=P) (F:={p}) (singleton_subset_iff.mpr hp) w


theorem mass_forced_cap {α : Type*} [DecidableEq α] {P F : Finset α}
    {w : α → ℝ} {cap : ℕ} (hcap : 0 < cap) (hF : F ⊆ P)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1)
    (hFsmall : (F.card:ℝ) ≤ (cap:ℝ)/2)
    (hsmall : ∑ p ∈ P, w p ≤ (cap:ℝ)/4) :
    (1/2:ℝ) * (∏ p ∈ F, w p) ≤
      ∑ U ∈ P.powerset.filter (fun U => F ⊆ U ∧ U.card ≤ cap), mass P U w := by
  classical
  let Q := P \ F
  let good := Q.powerset.filter (fun V => (V.card:ℝ) ≤ (cap:ℝ)/2)
  let bad := Q.powerset.filter (fun V => ¬ (V.card:ℝ) ≤ (cap:ℝ)/2)
  have hc : (0:ℝ)<cap := by exact_mod_cast hcap
  have hwQ : ∀ p ∈ Q, 0 ≤ w p ∧ w p ≤ 1 := fun p hp => hw p (mem_sdiff.mp hp).1
  have hsplit : (∑ V ∈ good, mass Q V w) + ∑ V ∈ bad, mass Q V w = 1 := by
    rw [show good = Q.powerset.filter (fun V => (V.card:ℝ) ≤ (cap:ℝ)/2) by rfl,
      show bad = Q.powerset.filter (fun V => ¬ (V.card:ℝ) ≤ (cap:ℝ)/2) by rfl,
      sum_filter_add_sum_filter_not, mass_total]
  have hbad : (cap:ℝ)/2 * (∑ V ∈ bad, mass Q V w) ≤ (cap:ℝ)/4 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ V ∈ bad, (V.card:ℝ) * mass Q V w := by
        apply sum_le_sum
        intro V hV
        have hV' := mem_filter.mp hV
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hV'.2)
          (mass_nonneg (mem_powerset.mp hV'.1) hwQ)
      _ ≤ ∑ V ∈ Q.powerset, (V.card:ℝ) * mass Q V w := by
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun V hV _ =>
          mul_nonneg (by positivity) (mass_nonneg (mem_powerset.mp hV) hwQ))
      _ = ∑ p ∈ Q, w p := mass_card_expectation Q w
      _ ≤ ∑ p ∈ P, w p :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ => (hw p hp).1)
      _ ≤ _ := hsmall
  have hbad2 : ∑ V ∈ bad, mass Q V w ≤ 1/2 := by
    by_contra! h
    have H := mul_lt_mul_of_pos_left h (show 0<(cap:ℝ)/2 by positivity)
    linarith
  have hgood : (1/2:ℝ) ≤ ∑ V ∈ good, mass Q V w := by linarith
  have himage : good.image (fun V => F ∪ V) ⊆
      P.powerset.filter (fun U => F ⊆ U ∧ U.card ≤ cap) := by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
    have hV' := mem_filter.mp hV
    have hVP : V ⊆ P := fun p hp => (mem_sdiff.mp (mem_powerset.mp hV'.1 hp)).1
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (union_subset hF hVP),subset_union_left,?_⟩
    have H := Finset.card_union_le F V
    have J : ((F ∪ V).card:ℝ) ≤ (F.card:ℝ)+(V.card:ℝ) := by exact_mod_cast H
    exact_mod_cast (show ((F ∪ V).card:ℝ) ≤ cap by linarith [hV'.2])
  calc
    _ ≤ (∏ p ∈ F,w p) * ∑ V ∈ good,mass Q V w := by
      rw [mul_comm (1/2:ℝ)]
      exact mul_le_mul_of_nonneg_left hgood (prod_nonneg (fun p hp => (hw p (hF hp)).1))
    _ = ∑ V ∈ good, mass P (F ∪ V) w := by
      rw [mul_sum]
      apply sum_congr rfl
      intro V hV
      exact (mass_union hF (mem_powerset.mp (mem_filter.mp hV).1) w).symm
    _ = ∑ V ∈ good.image (fun V => F ∪ V), mass P V w := by
      rw [sum_image]
      exact (union_left_inj_on P F).mono (by
        intro V hV
        exact (mem_filter.mp hV).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg himage (fun V hV _ =>
      mass_nonneg (mem_powerset.mp (mem_filter.mp hV).1) hw)

theorem exists_capped_sample {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (pairs : Finset β) (F : β → Finset α)
    (w : α → ℝ) (cap T : ℕ) (hcap : 0<cap)
    (hF : ∀ e ∈ pairs, F e ⊆ P ∧ ((F e).card:ℝ)≤(cap:ℝ)/2)
    (hw : ∀ p ∈ P, 0≤w p ∧ w p≤1)
    (hsmall : ∑ p ∈ P,w p≤(cap:ℝ)/4)
    (hlarge : (T:ℝ)<(1/2:ℝ)*∑ e ∈ pairs, ∏ p ∈ F e,w p) :
    ∃ U ⊆ P, U.card≤cap ∧ T<(pairs.filter (fun e => F e⊆U)).card := by
  classical
  let good := P.powerset.filter (fun U => U.card≤cap)
  have hsum : (1/2:ℝ)*∑ e ∈ pairs, ∏ p ∈ F e,w p ≤
      ∑ U ∈ good, ((pairs.filter (fun e => F e⊆U)).card:ℝ)*mass P U w := by
    rw [mul_sum]
    calc
      _ ≤ ∑ e ∈ pairs, ∑ U ∈ P.powerset.filter (fun U => F e⊆U ∧ U.card≤cap),mass P U w :=
        sum_le_sum (fun e he => mass_forced_cap hcap (hF e he).1 hw (hF e he).2 hsmall)
      _ = ∑ U ∈ good, ∑ e ∈ pairs, if F e⊆U then mass P U w else 0 := by
        simp only [good,sum_filter,ite_and]
        rw [sum_comm]
        apply sum_congr rfl
        intro U hU
        by_cases H : U.card≤cap <;> simp [H]
      _ = _ := by
        apply sum_congr rfl
        intro U hU
        rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_contra hn
  push Not at hn
  have hbound : ∑ U ∈ good, ((pairs.filter (fun e => F e⊆U)).card:ℝ)*mass P U w ≤ T := by
    calc
      _ ≤ ∑ U ∈ good, (T:ℝ)*mass P U w := by
        apply sum_le_sum
        intro U hU
        have hU' := mem_filter.mp hU
        have HH := hn U (mem_powerset.mp hU'.1) hU'.2
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast HH)
          (mass_nonneg (mem_powerset.mp hU'.1) hw)
      _ ≤ ∑ U ∈ P.powerset, (T:ℝ)*mass P U w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun U hU _ =>
          mul_nonneg (by positivity) (mass_nonneg (mem_powerset.mp hU) hw))
      _ = _ := by rw [← mul_sum,mass_total,mul_one]
  exact (not_lt_of_ge (hsum.trans hbound)) hlarge

end Erdos983Intermediate.Growth
