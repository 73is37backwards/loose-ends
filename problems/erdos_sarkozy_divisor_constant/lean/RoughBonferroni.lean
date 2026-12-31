module
public import problems.erdos_sarkozy_divisor_constant.lean.Bernoulli
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace ErdosSarkozySharp
open Finset
open scoped BigOperators Classical

noncomputable def truncInclusion {I:Type*} [DecidableEq I] (P:Finset I) (k:ℕ) (c:Finset I→ℝ) : ℝ :=
  ∑ j∈range (k+1),(-1:ℝ)^j * ∑ S∈P.powersetCard j,c S

theorem trunc_indicator {I:Type*} [DecidableEq I] {P U:Finset I} (hU:U⊆P) (k:ℕ) :
  truncInclusion P k (fun S=>if S⊆U then 1 else 0) =
    if U.card=0 then 1 else (-1:ℝ)^k*((U.card-1).choose k:ℝ) := by
  have hcount (j:ℕ) : (∑S∈P.powersetCard j,if S⊆U then (1:ℝ) else 0)=(U.card.choose j:ℝ) := by
    rw [←sum_filter]
    have he : (P.powersetCard j).filter (·⊆U)=U.powersetCard j := by
      ext S; simp only [mem_filter,mem_powersetCard]
      constructor
      · rintro ⟨⟨_,hc⟩,hs⟩; exact ⟨hs,hc⟩
      · rintro ⟨hs,hc⟩; exact ⟨⟨hs.trans hU,hc⟩,hs⟩
    rw [he]
    simp [card_powersetCard]
  unfold truncInclusion
  simp_rw [hcount]
  by_cases h0:U.card=0
  · simp only [h0,ite_true]
    rw [sum_range_succ']
    simp [Nat.choose_zero_succ]
  · have he:U.card=(U.card-1)+1:=by omega
    have H:=Int.alternating_sum_range_choose_eq_choose (n:=U.card-1) (m:=k)
    rw [←he] at H
    exact_mod_cast (show (∑ j∈range (k+1),((-1:ℤ)^j*(U.card.choose j:ℤ))) =
      if U.card=0 then 1 else (-1:ℤ)^k*((U.card-1).choose k:ℤ) by simpa [h0] using H)

theorem trunc_lower_indicator {I:Type*} [DecidableEq I] {P U:Finset I} (hU:U⊆P) {k:ℕ} (hk:Odd k) :
    truncInclusion P k (fun S=>if S⊆U then 1 else 0)≤(if U=∅ then 1 else 0) := by
  rw [trunc_indicator hU]
  by_cases h:U=∅
  · simp [h]
  · have hcard : U.card≠0:=by simpa using h
    simp only [hcard,ite_false,h,hk.neg_one_pow]
    nlinarith [Nat.cast_nonneg (α:=ℝ) ((U.card-1).choose k)]

theorem trunc_upper_indicator {I:Type*} [DecidableEq I] {P U:Finset I} (hU:U⊆P) {k:ℕ} (hk:Even k) :
    (if U=∅ then 1 else 0)≤truncInclusion P k (fun S=>if S⊆U then 1 else 0) := by
  rw [trunc_indicator hU]
  by_cases h:U=∅
  · simp [h]
  · have hcard : U.card≠0:=by simpa using h
    simp only [hcard,ite_false,h,hk.neg_one_pow]
    positivity

theorem trunc_weighted_sum {I J:Type*} [DecidableEq I] [DecidableEq J]
    (P:Finset I) (X:Finset J) (U:J→Finset I) (w:J→ℝ) (k:ℕ) :
    truncInclusion P k (fun S=> ∑ x∈X,if S⊆U x then w x else 0) =
      ∑ x∈X,w x*truncInclusion P k (fun S=>if S⊆U x then 1 else 0) := by
  unfold truncInclusion
  simp only [mul_sum]
  calc
    _ = ∑ j∈range (k+1),∑ x∈X,∑ S∈P.powersetCard j,
        (-1:ℝ)^j*(if S⊆U x then w x else 0) := by
      apply sum_congr rfl
      intro j hj
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro S hS
      by_cases h:S⊆U x <;> simp [h]; ring

theorem trunc_weighted_lower {I J:Type*} [DecidableEq I] [DecidableEq J]
    (P:Finset I) (X:Finset J) (U:J→Finset I) (w:J→ℝ) {k:ℕ} (hk:Odd k)
    (hU:∀x∈X,U x⊆P) (hw:∀x∈X,0≤w x) :
    truncInclusion P k (fun S=>∑ x∈X,if S⊆U x then w x else 0) ≤
      ∑ x∈X.filter (fun x=>U x=∅),w x := by
  rw [trunc_weighted_sum,sum_filter]
  apply sum_le_sum
  intro x hx
  have H := mul_le_mul_of_nonneg_left (trunc_lower_indicator (hU x hx) hk) (hw x hx)
  by_cases h:U x=∅ <;> simpa [h] using H

theorem trunc_weighted_upper {I J:Type*} [DecidableEq I] [DecidableEq J]
    (P:Finset I) (X:Finset J) (U:J→Finset I) (w:J→ℝ) {k:ℕ} (hk:Even k)
    (hU:∀x∈X,U x⊆P) (hw:∀x∈X,0≤w x) :
    (∑ x∈X.filter (fun x=>U x=∅),w x) ≤
      truncInclusion P k (fun S=>∑ x∈X,if S⊆U x then w x else 0) := by
  rw [trunc_weighted_sum,sum_filter]
  apply sum_le_sum
  intro x hx
  have H := mul_le_mul_of_nonneg_left (trunc_upper_indicator (hU x hx) hk) (hw x hx)
  by_cases h:U x=∅ <;> simpa [h] using H

theorem trunc_congr {I:Type*} [DecidableEq I] {P:Finset I} {k:ℕ} {c d:Finset I→ℝ}
    (h:∀ S⊆P,c S=d S) : truncInclusion P k c=truncInclusion P k d := by
  unfold truncInclusion
  apply sum_congr rfl
  intro j hj
  congr 1
  exact sum_congr rfl (fun S hS=>h S (mem_powersetCard.mp hS).1)

theorem rough_product_truncated {I:Type*} [DecidableEq I] (P:Finset I) (w:I→ℝ) {k:ℕ}
    (hk:Odd k) (hw:∀ p∈P,0≤w p ∧ w p≤1) :
    (∏ p ∈ P, (1 - w p)) - (∑ S ∈ P.powersetCard (k+1), ∏ p ∈ S, w p) ≤
      truncInclusion P k (fun S=>∏p∈S,w p) := by
  let X:=P.powerset
  let massw:=fun U=>mass P U w
  have he:Even (k+1):=hk.add_odd odd_one
  have H:=trunc_weighted_upper P X id massw he (fun U hU=>mem_powerset.mp hU) (fun U hU=>mass_nonneg (mem_powerset.mp hU) hw)
  have hleft : X.filter (fun U=>id U=∅)={∅} := by ext U; simp [X]; intro h; simp [h]
  rw [hleft,sum_singleton] at H
  have hprod:massw ∅=(∏ p ∈ P, (1 - w p)):=by simp [massw,mass]
  rw [hprod] at H
  have hcong : truncInclusion P (k+1) (fun S => ∑ x∈X,if S⊆id x then massw x else 0) =
      truncInclusion P (k+1) (fun S => ∏p∈S,w p) := by
    apply trunc_congr
    intro S hS
    rw [←sum_filter]
    exact mass_forced hS w
  rw [hcong] at H
  unfold truncInclusion at H ⊢
  rw [sum_range_succ,he.neg_one_pow,one_mul] at H
  linarith

#print axioms rough_product_truncated
end ErdosSarkozySharp
