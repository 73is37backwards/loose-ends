module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
@[expose] public section

namespace ErdosSarkozySharp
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


end ErdosSarkozySharp
