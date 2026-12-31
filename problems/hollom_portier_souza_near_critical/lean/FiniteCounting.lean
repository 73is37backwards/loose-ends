module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic
@[expose] public section

namespace RLOCount
open Finset
open scoped BigOperators Classical
noncomputable section

def cnt {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  ∑ x:α, if P x then 1 else 0
def size (α : Type*) [Fintype α] : ℝ := Fintype.card α
def prob {α : Type*} [Fintype α] (P : α → Prop) : ℝ := cnt P / size α

theorem cnt_eq_card {α:Type*} [Fintype α] (P:α→Prop) :
    cnt P=((univ.filter P).card:ℝ) := by
  simp [cnt]

theorem size_pos (α:Type*) [Fintype α] [Nonempty α] : 0 < size α := by
  unfold size; exact_mod_cast Fintype.card_pos

theorem cnt_nonneg {α:Type*} [Fintype α] (P:α→Prop) : 0≤cnt P := by unfold cnt; positivity

theorem cnt_mono {α:Type*} [Fintype α] {P Q:α→Prop} (h:∀x,P x→Q x) : cnt P≤cnt Q := by
  unfold cnt
  apply sum_le_sum
  intro x _
  by_cases hp:P x
  · simp [hp,h x hp]
  · by_cases hq:Q x <;> simp [hp,hq]

theorem cnt_complement {α:Type*} [Fintype α] (P:α→Prop) :
    cnt P+cnt (fun x=> ¬P x)=size α := by
  unfold cnt size
  rw [←sum_add_distrib]
  calc
    _ = ∑ _x:α,(1:ℝ) := by apply sum_congr rfl; intro x _; by_cases h:P x <;> simp [h]
    _ = _ := by simp

theorem cnt_inter_lower {α:Type*} [Fintype α] (P Q:α→Prop) :
    cnt P - cnt (fun x=> ¬Q x) ≤ cnt (fun x=>P x∧Q x) := by
  have he : cnt P = cnt (fun x=>P x∧Q x)+cnt (fun x=>P x∧¬Q x) := by
    unfold cnt
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h:P x <;> by_cases k:Q x <;> simp [h,k]
  have hm:=cnt_mono (P:=fun x=>P x∧¬Q x) (Q:=fun x=>¬Q x) (by intro x h; exact h.2)
  linarith

theorem cnt_equiv {α β:Type*} [Fintype α] [Fintype β] (e:α≃β) (Q:β→Prop) :
    cnt (fun x=>Q (e x)) = cnt Q := by
  unfold cnt
  exact e.sum_comp (fun y=>if Q y then 1 else 0)

theorem cnt_prod_sum {α β:Type*} [Fintype α] [Fintype β] (P:α×β→Prop) :
    cnt P = ∑ x:α, cnt (fun y:β=>P (x,y)) := by
  unfold cnt
  rw [Fintype.sum_prod_type]

theorem cnt_prod_lower {α β:Type*} [Fintype α] [Fintype β]
    (P:α→Prop) (Q:α×β→Prop) (c:ℝ)
    (h:∀x, P x→c*size β ≤ cnt (fun y:β=>Q (x,y))) :
    cnt P * (c*size β) ≤ cnt Q := by
  rw [cnt_prod_sum]
  calc
    _ = ∑ x:α, if P x then c*size β else 0 := by
      unfold cnt
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases hx:P x <;> simp [hx]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      by_cases hx:P x
      · simpa [hx] using h x hx
      · simpa [hx] using cnt_nonneg (fun y:β=>Q (x,y))

theorem prob_prod_lower {α β:Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (P:α→Prop) (Q:α×β→Prop) (c:ℝ)
    (h:∀x, P x→c≤prob (fun y:β=>Q (x,y))) :
    prob P*c≤prob Q := by
  have hs:=size_pos α
  have ht:=size_pos β
  have hl := cnt_prod_lower P Q c (by intro x hx; exact (le_div_iff₀ ht).mp (h x hx))
  unfold prob
  have he:size (α×β)=size α*size β:=by simp [size,Fintype.card_prod]
  rw [he,le_div_iff₀ (mul_pos hs ht)]
  calc
    _ = cnt P*(c*size β) := by field_simp
    _ ≤ _ := hl

theorem cnt_symmetry_lower {α:Type*} [Fintype α] (e:α≃α)
    (P Q:α→Prop) (h:∀ x, P x→ Q x ∨ Q (e x)) :
    cnt P≤2*cnt Q := by
  have hm := cnt_mono (P:=P) (Q:=fun x=> Q x∨Q (e x)) h
  have hu : cnt (fun x=>Q x∨Q (e x))≤cnt Q+cnt (fun x=>Q (e x)) := by
    unfold cnt
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hx:Q x <;> by_cases hy:Q (e x) <;> simp [hx,hy]
  rw [cnt_equiv e Q] at hu
  linarith

end
end RLOCount
