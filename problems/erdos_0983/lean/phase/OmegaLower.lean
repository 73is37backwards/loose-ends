module
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Erdos983Intermediate
open Finset
open scoped BigOperators

private theorem weighted_subset_recurrence (P : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) :
    ∑ S ∈ P.powersetCard j, (∏ p ∈ S, w p) * ∑ q ∈ P \ S, w q =
      (j+1:ℝ) * ∑ T ∈ P.powersetCard (j+1), ∏ p ∈ T, w p := by
  classical
  let X := (P.powersetCard j).sigma (fun S => P \ S)
  let Y := (P.powersetCard (j+1)).sigma (fun T => T)
  have heq : ∑ x ∈ X, (∏ p ∈ x.1, w p)*w x.2 =
      ∑ y ∈ Y, ∏ p ∈ y.1, w p := by
    refine Finset.sum_bij' (s := X) (t := Y)
      (f := fun x => (∏ p ∈ x.1, w p)*w x.2) (g := fun y => ∏ p ∈ y.1,w p)
      (fun x _ => ⟨insert x.2 x.1,x.2⟩) (fun y _ => ⟨y.1.erase y.2,y.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hS,hq⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hSP,hSc⟩ := Finset.mem_powersetCard.mp hS
      obtain ⟨hqP,hqS⟩ := Finset.mem_sdiff.mp hq
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hqP hSP,by rw [Finset.card_insert_of_notMem hqS,hSc]⟩,
        Finset.mem_insert_self _ _⟩
    · intro y hy
      obtain ⟨hT,hq⟩ := Finset.mem_sigma.mp hy
      obtain ⟨hTP,hTc⟩ := Finset.mem_powersetCard.mp hT
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨(Finset.erase_subset _ _).trans hTP,by rw [Finset.card_erase_of_mem hq,hTc]; omega⟩,
        Finset.mem_sdiff.mpr ⟨hTP hq,Finset.notMem_erase _ _⟩⟩
    · intro x hx
      obtain ⟨_,hq⟩ := Finset.mem_sigma.mp hx
      have H := (Finset.mem_sdiff.mp hq).2
      rcases x with ⟨S,q⟩
      simp only [Finset.erase_insert H]
    · intro y hy
      obtain ⟨_,hq⟩ := Finset.mem_sigma.mp hy
      rcases y with ⟨T,q⟩
      simp only [Finset.insert_erase hq]
    · intro x hx
      obtain ⟨_,hq⟩ := Finset.mem_sigma.mp hx
      rw [Finset.prod_insert (Finset.mem_sdiff.mp hq).2,mul_comm]
  simp only [X,Y,Finset.sum_sigma] at heq
  calc
    _ = ∑ S ∈ P.powersetCard j, ∑ q ∈ P \ S, (∏ p ∈ S,w p)*w q := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.mul_sum]
    _ = ∑ T ∈ P.powersetCard (j+1), ∑ q ∈ T, ∏ p ∈ T, w p := heq
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      simp only [Finset.sum_const,nsmul_eq_mul, (Finset.mem_powersetCard.mp hT).2, Nat.cast_add,Nat.cast_one]

/-- Lower bound the elementary symmetric polynomial in weights bounded by W.
We use H−mW rather than H−(m−1)W to simplify the induction. -/
theorem weighted_subset_lower (P : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) (W : ℝ)
    (hW : 0 ≤ W) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ W)
    (hH : 0 ≤ (∑ p ∈ P, w p)-(m:ℝ)*W) :
    ((∑ p ∈ P, w p)-(m:ℝ)*W)^m/(m.factorial:ℝ) ≤
      ∑ S ∈ P.powersetCard m, ∏ p ∈ S, w p := by
  classical
  let H := ∑ p ∈ P,w p
  let T := H-(m:ℝ)*W
  let E := fun j : ℕ => ∑ S ∈ P.powersetCard j, ∏ p ∈ S,w p
  have hT : 0 ≤ T := hH
  have hrec (j : ℕ) (hj : j ≤ m) : T*E j ≤ (j+1:ℝ)*E (j+1) := by
    change T*(∑ S ∈ P.powersetCard j, ∏ p ∈ S,w p) ≤ (j+1:ℝ)*(∑ S ∈ P.powersetCard (j+1),∏ p ∈ S,w p)
    rw [← weighted_subset_recurrence,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    obtain ⟨hSP,hSc⟩ := Finset.mem_powersetCard.mp hS
    have hsum : ∑ p ∈ S,w p ≤ (j:ℝ)*W := by
      calc
        _ ≤ ∑ _p ∈ S,W := Finset.sum_le_sum fun p hp => (hw p (hSP hp)).2
        _ = _ := by simp [hSc]
    have hrem := Finset.sum_sdiff hSP (f := w)
    have hjR : (j:ℝ) ≤ m := by exact_mod_cast hj
    have hTrem : T ≤ ∑ p ∈ P \ S,w p := by
      change H-(m:ℝ)*W ≤ _
      change (∑ p ∈ P \ S,w p)+(∑ p ∈ S,w p) = H at hrem
      linarith [mul_le_mul_of_nonneg_right hjR hW]
    have hprod : 0 ≤ ∏ p ∈ S,w p := Finset.prod_nonneg fun p hp => (hw p (hSP hp)).1
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_left hTrem hprod
  have hi : ∀ j ≤ m, T^j ≤ (j.factorial:ℝ)*E j := by
    intro j
    induction j with
    | zero => intro _; simp [E]
    | succ j ih =>
      intro hj
      have H := mul_le_mul_of_nonneg_left (ih (by omega)) hT
      have H' := mul_le_mul_of_nonneg_left (hrec j (by omega)) (show (0:ℝ)≤j.factorial by positivity)
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      calc
        T^(j+1) = T*T^j := by ring
        _ ≤ T*((j.factorial:ℝ)*E j) := H
        _ = (j.factorial:ℝ)*(T*E j) := by ring
        _ ≤ (j.factorial:ℝ)*((j+1:ℝ)*E (j+1)) := H'
        _ = _ := by ring
  change T^m/(m.factorial:ℝ) ≤ E m
  apply (div_le_iff₀ (show (0:ℝ)<m.factorial by exact_mod_cast Nat.factorial_pos m)).mpr
  simpa only [mul_comm] using hi m le_rfl

/-- Distinct positive primes in P yield a lower bound for the reciprocal product sum. -/
theorem harmonic_subset_lower (P : Finset ℕ) (m : ℕ) (a : ℝ)
    (ha : 0 < a) (hP : ∀ p ∈ P, a ≤ (p:ℝ))
    (hH : 0 ≤ (∑ p ∈ P, (1:ℝ)/p)-(m:ℝ)/a) :
    ((∑ p ∈ P, (1:ℝ)/p)-(m:ℝ)/a)^m/(m.factorial:ℝ) ≤
      ∑ S ∈ P.powersetCard m, (1:ℝ)/(∏ p ∈ S, (p:ℝ)) := by
  have H := weighted_subset_lower P (fun p => (1:ℝ)/p) m (1/a) (by positivity)
    (fun p hp => ⟨by positivity, one_div_le_one_div_of_le ha (hP p hp)⟩)
    (by simpa only [div_eq_mul_inv,one_mul] using hH)
  simpa only [Finset.prod_inv_distrib,Finset.prod_div_distrib,Finset.prod_const_one,div_eq_mul_inv,one_mul] using H

/-- For each distinct cofactor support of size m, attach a prime outside P.
Such products are injectively labelled by the cofactor support and that prime. -/
theorem count_from_harmonic_subsets (P : Finset ℕ) (Q : Finset ℕ → Finset ℕ)
    (n m : ℕ) (D : ℝ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ S ∈ P.powersetCard m, ∀ q ∈ Q S, Nat.Prime q ∧ q ∉ P ∧
      (∏ p ∈ S,p)*q ≤ n)
    (hcard : ∀ S ∈ P.powersetCard m, D/(∏ p ∈ S,(p:ℝ)) ≤ ((Q S).card:ℝ)) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ (∀ a ∈ A, m < a.primeFactors.card) ∧
      D*(∑ S ∈ P.powersetCard m, (1:ℝ)/(∏ p ∈ S,(p:ℝ))) ≤ (A.card:ℝ) := by
  classical
  let X := (P.powersetCard m).sigma Q
  let f : (Σ _ : Finset ℕ, ℕ) → ℕ := fun x => (∏ p ∈ x.1,p)*x.2
  let A := X.image f
  have hfactor (S : Finset ℕ) (q : ℕ) (hS : S ∈ P.powersetCard m) (hq : q ∈ Q S) :
      (f ⟨S,q⟩).primeFactors = S ∪ {q} := by
    have hp : ∀ p ∈ S, Nat.Prime p := fun p hp => hP p ((Finset.mem_powersetCard.mp hS).1 hp)
    have hprod : 0 < ∏ p ∈ S,p := Finset.prod_pos fun p hp' => (hp p hp').pos
    change ((∏ p ∈ S,p)*q).primeFactors = _
    rw [Nat.primeFactors_mul hprod.ne' (hQ S hS q hq).1.ne_zero,
      Nat.primeFactors_prod hp,Nat.Prime.primeFactors (hQ S hS q hq).1]
  have hinj : Set.InjOn f X := by
    intro x hx y hy he
    rcases x with ⟨S,q⟩
    rcases y with ⟨T,r⟩
    obtain ⟨hS,hq⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hT,hr⟩ := Finset.mem_sigma.mp hy
    have hSsub := (Finset.mem_powersetCard.mp hS).1
    have hTsub := (Finset.mem_powersetCard.mp hT).1
    have hqnot := (hQ S hS q hq).2.1
    have hrnot := (hQ T hT r hr).2.1
    have hf := (hfactor S q hS hq).symm.trans ((congrArg Nat.primeFactors he).trans (hfactor T r hT hr))
    have hqr : q = r := by
      have hm : q ∈ T ∪ {r} := hf ▸ Finset.mem_union_right S (Finset.mem_singleton_self q)
      rcases Finset.mem_union.mp hm with hm|hm
      · exact False.elim (hqnot (hTsub hm))
      · simpa using hm
    subst r
    have hST : S = T := by
      ext p
      constructor
      · intro hp
        have hm : p ∈ T ∪ {q} := hf ▸ Finset.mem_union_left _ hp
        rcases Finset.mem_union.mp hm with hm|hm
        · exact hm
        · have : p = q := Finset.mem_singleton.mp hm
          exact False.elim (hqnot (this ▸ hSsub hp))
      · intro hp
        have hm : p ∈ S ∪ {q} := hf.symm ▸ Finset.mem_union_left _ hp
        rcases Finset.mem_union.mp hm with hm|hm
        · exact hm
        · have : p = q := Finset.mem_singleton.mp hm
          exact False.elim (hqnot (this ▸ hTsub hp))
    subst T
    rfl
  refine ⟨A,?_,?_,?_⟩
  · intro a ha
    obtain ⟨⟨S,q⟩,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hS,hq⟩ := Finset.mem_sigma.mp hx
    have hprod : 0 < ∏ p ∈ S,p := Finset.prod_pos fun p hp => (hP p ((Finset.mem_powersetCard.mp hS).1 hp)).pos
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hprod (hQ S hS q hq).1.pos,(hQ S hS q hq).2.2⟩
  · intro a ha
    obtain ⟨⟨S,q⟩,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hS,hq⟩ := Finset.mem_sigma.mp hx
    rw [hfactor S q hS hq,Finset.union_comm,Finset.singleton_union,
      Finset.card_insert_of_notMem (fun H => (hQ S hS q hq).2.1 ((Finset.mem_powersetCard.mp hS).1 H)),
      (Finset.mem_powersetCard.mp hS).2]
    omega
  · have hAcard : A.card = ∑ S ∈ P.powersetCard m,(Q S).card := by
      rw [show A = X.image f by rfl,Finset.card_image_of_injOn hinj,show X = (P.powersetCard m).sigma Q by rfl, Finset.card_sigma]
    rw [hAcard,Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS => (by simpa only [div_eq_mul_inv,one_mul] using hcard S hS)

/-- The arithmetic tail count following from the harmonic lower bound. -/
theorem harmonic_omega_tail_lower (P : Finset ℕ) (Q : Finset ℕ → Finset ℕ)
    (n m : ℕ) (D a : ℝ) (ha : 0 < a) (hD : 0 ≤ D)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ a ≤ (p:ℝ))
    (hH : 0 ≤ (∑ p ∈ P, (1:ℝ)/p)-(m:ℝ)/a)
    (hQ : ∀ S ∈ P.powersetCard m, ∀ q ∈ Q S, Nat.Prime q ∧ q ∉ P ∧
      (∏ p ∈ S,p)*q ≤ n)
    (hcard : ∀ S ∈ P.powersetCard m, D/(∏ p ∈ S,(p:ℝ)) ≤ ((Q S).card:ℝ)) :
    D*(((∑ p ∈ P, (1:ℝ)/p)-(m:ℝ)/a)^m/(m.factorial:ℝ)) ≤
      (((Icc 1 n).filter (fun a => m < a.primeFactors.card)).card:ℝ) := by
  obtain ⟨A,hA,hω,hcount⟩ := count_from_harmonic_subsets P Q n m D (fun p hp => (hP p hp).1) hQ hcard
  have hsub : A ⊆ (Icc 1 n).filter (fun a => m < a.primeFactors.card) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨hA ha,hω a ha⟩
  exact (mul_le_mul_of_nonneg_left (harmonic_subset_lower P m a ha (fun p hp => (hP p hp).2) hH) hD).trans
    (hcount.trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))

end Erdos983Intermediate
