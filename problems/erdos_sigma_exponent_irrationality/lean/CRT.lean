module
public import problems.erdos_sigma_exponent_irrationality.lean.Defs
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.GCD.BigOperators
@[expose] public section

namespace ErdosSigmaExponent

open Finset Nat
open scoped BigOperators

lemma large_prime_set (M D : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ M < p) ∧
      (D : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  by_contra! h
  have H := not_summable_one_div_on_primes
  apply H
  apply summable_of_sum_le (c := (M+1 : ℕ) + (D : ℝ))
  · intro p
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · intro s
    let P := s.filter (fun p => p.Prime ∧ M < p)
    let Q := s.filter (fun p => p.Prime ∧ p ≤ M)
    have hD := h P (by intro p hp; exact (mem_filter.mp hp).2)
    have hQ : ∑ p ∈ Q, (1 : ℝ) / p ≤ (M+1 : ℕ) := by
      calc
        _ ≤ ∑ _p ∈ Q, (1:ℝ) := by
          apply sum_le_sum
          intro p hp
          have hp' := (mem_filter.mp hp).2.1.pos
          exact div_le_one_of_le₀ (by exact_mod_cast hp') (by exact_mod_cast hp'.le)
        _ = (Q.card : ℝ) := by simp
        _ ≤ (M+1 : ℕ) := by
          have hc := card_le_card (show Q ⊆ range (M+1) by
            intro p hp
            exact mem_range.mpr (by have := (mem_filter.mp hp).2.2; omega))
          rw [card_range] at hc
          exact_mod_cast hc
    have hsplit : (s.filter Nat.Prime) = P ∪ Q := by
      ext p
      simp only [mem_filter, mem_union, P, Q]
      by_cases hp : p.Prime <;> by_cases hs : p ∈ s <;> simp [hp,hs]; omega
    have hdis : Disjoint P Q := by
      apply disjoint_left.mpr
      intro p hp hq
      have := (mem_filter.mp hp).2.2
      have := (mem_filter.mp hq).2.2
      omega
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← sum_filter]
    change ∑ p ∈ s.filter Nat.Prime, (1:ℝ)/p ≤ _
    rw [hsplit, sum_union hdis]
    linarith

lemma sigma_growth_of_prime_set {P : Finset ℕ} {D n : ℕ}
    (hn : 0 < n) (hprime : ∀ p ∈ P, p.Prime)
    (hdiv : ∀ p ∈ P, p ∣ n) (hD : (D : ℝ) ≤ ∑ p ∈ P, (1:ℝ)/p) :
    D*n ≤ sig n := by
  have hs : P ⊆ n.divisors := by
    intro p hp
    exact mem_divisors.mpr ⟨hdiv p hp, hn.ne'⟩
  have hsum : ∑ p ∈ P, n/p ≤ sig n := by
    rw [sig, ArithmeticFunction.sigma_eq_sum_div]
    simp only [pow_one]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have heq : ∑ p ∈ P, ((n/p : ℕ) : ℝ) = (n:ℝ) * ∑ p ∈ P, (1:ℝ)/p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
    have hm : ((n/p:ℕ):ℝ) * p = n := by exact_mod_cast Nat.div_mul_cancel (hdiv p hp)
    rw [mul_one_div]
    apply (eq_div_iff hp0).2
    exact hm
  have hs' : ∑ p ∈ P, ((n/p : ℕ) : ℝ) ≤ (sig n : ℝ) := by exact_mod_cast hsum
  rw [heq] at hs'
  have h := mul_le_mul_of_nonneg_left hD (show (0:ℝ) ≤ n by positivity)
  exact_mod_cast (show (D:ℝ)*n ≤ (sig n:ℝ) by nlinarith)

theorem progression_growth (J D : ℕ) :
    ∃ M r : ℕ, 0 < M ∧ ∀ j < J, ∀ n : ℕ,
      (n+1)%M=(r+j+1)%M → D*(n+1) ≤ expn n := by
  induction J with
  | zero => exact ⟨1,0,by decide, by simp⟩
  | succ J ih =>
    obtain ⟨M,r,hM,hprev⟩ := ih
    obtain ⟨P,hP,hD⟩ := large_prime_set M D
    let B := ∏ p ∈ P, p
    have hB : 0 < B := prod_pos (fun p hp => (hP p hp).1.pos)
    have hcop : M.Coprime B := Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.Prime.coprime_iff_not_dvd (hP p hp).1).2
        (fun hd => (not_le_of_gt (hP p hp).2) (Nat.le_of_dvd hM hd)) |>.symm
    let a := B*(J+1) - (J+1)
    let c := Nat.chineseRemainder hcop r a
    refine ⟨M*B,c.val,Nat.mul_pos hM hB,?_⟩
    intro j hj n hn
    have hh : n+1 ≡ c.val+j+1 [MOD M*B] := hn
    by_cases hj' : j < J
    · apply hprev j hj' n
      exact (hh.of_dvd (dvd_mul_right M B)).trans ((c.property.1.add_right j).add_right 1)
    · have hje : j = J := by omega
      subst j
      have hBdiv : B ∣ n+1 := by
        apply Nat.modEq_zero_iff_dvd.mp
        have h1 := (hh.of_dvd (dvd_mul_left B M)).trans ((c.property.2.add_right J).add_right 1)
        have ha : a + J + 1 = B*(J+1) := by
          dsimp [a]
          have : J+1 ≤ B*(J+1) := Nat.le_mul_of_pos_left _ hB
          omega
        rw [ha] at h1
        exact h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right B (J+1)))
      have hs := sigma_growth_of_prime_set (P:=P) (D:=D) (n:=n+1) (by omega)
        (fun p hp => (hP p hp).1) (fun p hp => (dvd_prod_of_mem id hp).trans hBdiv) hD
      unfold expn
      omega

end ErdosSigmaExponent
