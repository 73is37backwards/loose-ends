module

public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic

@[expose] public section


open Finset
open scoped BigOperators
namespace NathansonComparison

/-- Prime reciprocals remain unbounded in finite sums after any fixed cutoff. -/
theorem exists_prime_tail_sum (P0 : ℕ) (b : ℝ) :
    ∃ S : Finset ℕ, (∀ p∈S,p.Prime ∧ P0≤p) ∧ b<∑ p∈S,(1:ℝ)/p := by
  classical
  let f : ℕ→ℝ := Set.indicator {p | Nat.Prime p} (fun p=>(1:ℝ)/p)
  have hf : ∀ p, 0≤f p := by
    intro p
    unfold f
    by_cases hp : Nat.Prime p <;> simp [hp]
  have hex : ∃ s : Finset ℕ, b + (∑ p∈range P0,f p) < ∑ p∈s,f p := by
    by_contra! hh
    exact not_summable_one_div_on_primes (summable_of_sum_le hf hh)
  obtain ⟨s,hs⟩:=hex
  let t:=s.filter (fun p=>P0≤p)
  let T:=t.filter Nat.Prime
  refine ⟨T,?_,?_⟩
  · intro p hp
    obtain ⟨hpt,hprime⟩:=mem_filter.mp hp
    exact ⟨hprime,(mem_filter.mp hpt).2⟩
  have hlowsub : s.filter (fun p=>¬P0≤p) ⊆ range P0 := by
    intro p hp
    exact mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  have hlow : ∑ p∈s.filter (fun p=>¬P0≤p),f p ≤ ∑ p∈range P0,f p :=
    sum_le_sum_of_subset_of_nonneg hlowsub (fun p _ _=>hf p)
  have hhi : ∑ p∈t,f p=∑ p∈T,(1:ℝ)/p := by
    unfold T
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    simp [f,Set.indicator_apply]
  have hsplit : ∑ p∈t,f p + ∑ p∈s.filter (fun p=>¬P0≤p),f p = ∑ p∈s,f p :=
    sum_filter_add_sum_filter_not s (fun p=>P0≤p) f
  rw [hhi] at hsplit
  linarith

/-- A useful elementary estimate avoids transcendental products. -/
theorem prod_one_sub_mul_one_add_sum {α : Type*} (S : Finset α) (x : α→ℝ)
    (hx : ∀ i∈S,0≤x i ∧ x i≤1) :
    (∏ i∈S,(1-x i))*(1+∑ i∈S,x i) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hxa := hx a (mem_insert_self _ _)
    have hS : ∀ i∈S,0≤x i ∧ x i≤1 := fun i hi=>hx i (mem_insert_of_mem hi)
    have hP : 0≤∏ i∈S,(1-x i) := prod_nonneg (fun i hi=>sub_nonneg.mpr (hS i hi).2)
    have hs : 0≤∑ i∈S,x i := sum_nonneg (fun i hi=>(hS i hi).1)
    have hstep : (1-x a)*(1+x a+∑ i∈S,x i) ≤ 1+∑ i∈S,x i := by
      nlinarith [mul_nonneg hxa.1 hs,sq_nonneg (x a)]
    calc
      _ = (∏ i∈S,(1-x i))*((1-x a)*(1+x a+∑ i∈S,x i)) := by
        rw [prod_insert ha,sum_insert ha]
        ring
      _ ≤ (∏ i∈S,(1-x i))*(1+∑ i∈S,x i) := mul_le_mul_of_nonneg_left hstep hP
      _ ≤ 1 := ih hS

/-- For any fixed integer loss factor, select distinct large primes overcoming that
factor by the product of their omitted residue fractions. -/
theorem exists_prime_product_small (P0 C : ℕ) :
    ∃ S : Finset ℕ, (∀ p∈S,p.Prime ∧ P0≤p) ∧
      C*(∏ p∈S,(p-1)) < ∏ p∈S,p := by
  classical
  obtain ⟨S,hS,hs⟩ := exists_prime_tail_sum P0 (C:ℝ)
  refine ⟨S,hS,?_⟩
  have hpos : ∀ p∈S, 0<(p:ℝ) := fun p hp=>by exact_mod_cast (hS p hp).1.pos
  have h2 : ∀ p∈S, (2:ℝ)≤p := fun p hp=>by exact_mod_cast (hS p hp).1.two_le
  have hx : ∀ p∈S,0≤(1:ℝ)/p ∧ (1:ℝ)/p≤1 := by
    intro p hp
    have H := h2 p hp
    exact ⟨by positivity,(div_le_iff₀ (hpos p hp)).mpr (by linarith)⟩
  have hP : 0<∏ p∈S,(1-(1:ℝ)/p) := by
    apply prod_pos
    intro p hp
    apply sub_pos.mpr
    exact (div_lt_iff₀ (hpos p hp)).mpr (by have := h2 p hp; linarith)
  have hb := prod_one_sub_mul_one_add_sum S (fun p=>(1:ℝ)/p) hx
  have hsmall : (C:ℝ)*(∏ p∈S,(1-(1:ℝ)/p))<1 := by
    calc
      _ = (∏ p∈S,(1-(1:ℝ)/p))*(C:ℝ) := mul_comm _ _
      _ < (∏ p∈S,(1-(1:ℝ)/p))*(1+∑ p∈S,(1:ℝ)/p) :=
        mul_lt_mul_of_pos_left (by linarith) hP
      _ ≤ 1 := hb
  have hratio : (∏ p∈S,(1-(1:ℝ)/p)) =
      ((∏ p∈S,(p-1):ℕ):ℝ)/((∏ p∈S,p:ℕ):ℝ) := by
    push_cast
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (show 1≤p from (hS p hp).1.one_lt.le)]
    push_cast
    field_simp [ne_of_gt (hpos p hp)]
  have hprod : 0 < ((∏ p∈S,p:ℕ):ℝ) := by
    push_cast
    exact prod_pos hpos
  rw [hratio,←mul_div_assoc] at hsmall
  have hh := (div_lt_iff₀ hprod).mp hsmall
  rw [one_mul] at hh
  exact_mod_cast hh

#print axioms exists_prime_tail_sum
#print axioms exists_prime_product_small
end NathansonComparison
