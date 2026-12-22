module


public import problems.pure_sparse_gapsets_growth.lean.SingletonEncoding
public import problems.pure_sparse_gapsets_growth.lean.StatePolynomial
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section


open Finset
open scoped BigOperators
namespace GapsetGrowth
namespace Param

abbrev SingletonFiber (v d : ℕ) := {p : Param // p.Positive v d ∧ p.C.card=1}
abbrev UpperAllowed (d : ℕ) := {up : Fin d→Fin 3 //
  (∀ k,up k≠2) ∧ (∀ k,k.val+1=d→up k=1)}
abbrev LowerChoices (v : ℕ) := Fin ((v-1)/2)→Fin 3

def singletonProdEquiv (v d : ℕ) (hv:0<v) :
    SingletonFiber v d ≃ LowerChoices v × UpperAllowed d :=
  (singletonEquiv v d hv).trans {
    toFun := fun s => (s.val.1,⟨s.val.2,s.property⟩)
    invFun := fun s => ⟨(s.1,s.2.val),s.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

@[instance_reducible] noncomputable def singletonFintype (v d : ℕ) (hv:0<v) : Fintype (SingletonFiber v d) :=
  Fintype.ofEquiv (LowerChoices v × UpperAllowed d) (singletonProdEquiv v d hv).symm

noncomputable def singleton_weight_sum {R : Type*} [CommSemiring R] (x : R) (v d : ℕ) (hv:0<v) : R :=
  letI := singletonFintype v d hv
  ∑ p : SingletonFiber v d, x^p.val.weight

theorem singleton_weight_sum_states {R : Type*} [CommSemiring R] (x:R)
    (v d:ℕ) (hv:0<v) :
    singleton_weight_sum x v d hv =
      x^(1+midpoint v+d) * (∑ lo : LowerChoices v,x^(∑ i,lowCost (lo i))) *
      (∑ up : UpperAllowed d,x^(∑ k,upperCost (up.val k))) := by
  let _ := singletonFintype v d hv
  unfold singleton_weight_sum
  let e := singletonProdEquiv v d hv
  calc
    _ = ∑ s : LowerChoices v × UpperAllowed d,
      x^(1+midpoint v+d) * x^(∑ i,lowCost (s.1 i)) *
      x^(∑ k,upperCost (s.2.val k)) := by
        apply Fintype.sum_equiv e
        intro p
        rw [weight_exponents p.property.1,pow_add,pow_add]
        rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [←mul_sum]
      rw [←sum_mul,←mul_sum]


theorem singleton_weight_sum_indicator {R : Type*} [CommSemiring R] (x:R)
    (v d:ℕ) (hv:0<v) :
    singleton_weight_sum x v d hv =
      x^(1+midpoint v) *
      (∑ lo : LowerChoices v,x^(∑ i,lowCost (lo i))) *
      (∑ up : Fin d→Fin 3,
        if (∀ k,up k≠2) ∧ (∀ k,k.val+1=d→up k=1)
        then x^(d+∑ k,upperCost (up k)) else 0) := by
  rw [singleton_weight_sum_states]
  have hu : ∑ up : UpperAllowed d,x^(∑ k,upperCost (up.val k)) =
      ∑ up ∈ (univ : Finset (Fin d→Fin 3)).filter
        (fun up => (∀ k,up k≠2) ∧ (∀ k,k.val+1=d→up k=1)),
        x^(∑ k,upperCost (up k)) := by
    exact (Finset.sum_subtype
      ((univ : Finset (Fin d→Fin 3)).filter
        (fun up => (∀ k,up k≠2) ∧ (∀ k,k.val+1=d→up k=1)))
      (fun z => by simp only [mem_filter,mem_univ,true_and])
      (fun z => x^(∑ k,upperCost (z k)))).symm
  have hsum : (∑ up : Fin d→Fin 3,
        if (∀ k,up k≠2) ∧ (∀ k,k.val+1=d→up k=1)
        then x^(d+∑ k,upperCost (up k)) else 0) =
      x^d * ∑ up : UpperAllowed d,x^(∑ k,upperCost (up.val k)) := by
    rw [←sum_filter,hu,mul_sum]
    apply sum_congr rfl
    intro up _
    exact pow_add _ _ _
  rw [hsum,pow_add]
  ac_rfl


/-- Local upper weight: consumes a unit of width at every position and a unit
for each included point. The final position is forced; C is singleton. -/
def singletonUpperLocal {R:Type*} [CommSemiring R] (x:R) (d:ℕ) (k:Fin d) (s:Fin 3) : R :=
  if s=2 ∨ (k.val+1=d ∧ s≠1) then 0 else x^(if s=1 then 2 else 1)

lemma singletonUpper_cost (s : Fin 3) (hs : s≠2) :
    (if s=1 then 2 else 1) = 1+upperCost s := by
  fin_cases s <;> simp [upperCost] at *

lemma upper_indicator_product {R:Type*} [CommSemiring R] (x:R) (d:ℕ) (up:Fin d→Fin 3) :
    (if (∀ k,up k≠2) ∧ (∀ k,k.val+1=d→up k=1)
        then x^(d+∑ k,upperCost (up k)) else 0) =
    ∏ k,singletonUpperLocal x d k (up k) := by
  classical
  by_cases h : (∀ k,up k≠2) ∧ (∀ k,k.val+1=d→up k=1)
  · rw [ite_eq_left h]
    have hloc : ∀ k:Fin d, singletonUpperLocal x d k (up k) =
        x^(1+upperCost (up k)) := by
      intro k
      have hbad : ¬ (up k=2 ∨ (k.val+1=d ∧ up k≠1)) := by
        rintro (hc | ⟨hk,hn⟩)
        · exact h.1 k hc
        · exact hn (h.2 k hk)
      rw [singletonUpperLocal,ite_eq_right hbad,singletonUpper_cost _ (h.1 k)]
    simp_rw [hloc,prod_pow_eq_pow_sum,sum_add_distrib]
    simp
  · rw [ite_eq_right h]
    have hb : ∃ k:Fin d, up k=2 ∨ (k.val+1=d ∧ up k≠1) := by
      by_contra hn
      apply h
      constructor
      · intro k hc
        exact hn ⟨k,Or.inl hc⟩
      · intro k hk
        by_contra hne
        exact hn ⟨k,Or.inr ⟨hk,hne⟩⟩
    obtain ⟨k,hk⟩:=hb
    symm
    apply Finset.prod_eq_zero (mem_univ k)
    simp [singletonUpperLocal,hk]

theorem singleton_weight_sum_local {R:Type*} [CommSemiring R] (x:R) (v d:ℕ) (hv:0<v) :
    singleton_weight_sum x v d hv =
      x^(1+midpoint v) *
      (∑ lo : LowerChoices v,x^(∑ i,lowCost (lo i))) *
      (∑ up : Fin d→Fin 3, ∏ k,singletonUpperLocal x d k (up k)) := by
  rw [singleton_weight_sum_indicator]
  simp_rw [upper_indicator_product]


open PowerSeries
open scoped PowerSeries

theorem singleton_weight_sum_series (v d:ℕ) (hv:0<v) :
    singleton_weight_sum (X:ℝ⟦X⟧) v d hv =
      X^(1+midpoint v) * (2*X+X^2)^((v-1)/2) *
      (if d=0 then 1 else X^2*(X+X^2)^(d-1)) := by
  rw [singleton_weight_sum_local]
  change X^(1+midpoint v) *
      (∑ lo : LowerChoices v,(X:ℝ⟦X⟧)^(∑ i,if lo i=2 then 2 else 1)) *
      (∑ up : Fin d→Fin 3, ∏ k,GapsetGrowth.upperLocal d k (up k)) = _
  rw [GapsetGrowth.low_states_polynomial]
  cases d
  · rw [GapsetGrowth.upper_states_poly_empty]
    simp
  · rw [GapsetGrowth.upper_states_poly_succ]
    simp

#print axioms singleton_weight_sum_states
#print axioms singleton_weight_sum_indicator
#print axioms singleton_weight_sum_local
#print axioms singleton_weight_sum_series
end Param
end GapsetGrowth
