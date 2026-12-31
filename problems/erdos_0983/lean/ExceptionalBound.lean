module

public import problems.erdos_0983.lean.FiniteUpper
public import problems.erdos_0983.lean.Exceptional
@[expose] public section

namespace Erdos983Intermediate
open Finset
open scoped BigOperators

open Classical in
private theorem rough_square_exception_real (n y : ℕ) (hy : 0 < y) :
    (((Icc 1 n).filter (fun a => ¬ Erdos983Intermediate.Finite.NoRoughSquare a y)).card : ℝ) ≤ (n:ℝ)/y := by
  classical
  let A2 := (Icc 1 n).filter (fun a => ¬ Erdos983Intermediate.Finite.NoRoughSquare a y)
  change (A2.card : ℝ) ≤ (n:ℝ)/y
  let P := (Icc (y+1) n).filter Nat.Prime
  let D := P.image (fun p : ℕ => p^2)
  have hP : P ⊆ Ioc y n := by
    intro p hp
    have H := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mpr ⟨by omega,H.2⟩
  have hA2 : ∀ a ∈ A2, 0 < a ∧ a ≤ n := by
    intro a ha
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hD : ∀ a ∈ A2, ∃ d ∈ D, d ∣ a := by
    intro a ha
    have hbad := (Finset.mem_filter.mp ha).2
    unfold Erdos983Intermediate.Finite.NoRoughSquare at hbad
    push Not at hbad
    obtain ⟨p,hp,hpy,hdiv⟩ := hbad
    have hpd : p ∣ a := (show p ∣ p^2 by simp [pow_two]).trans hdiv
    have hpN := (Nat.le_of_dvd (hA2 a ha).1 hpd).trans (hA2 a ha).2
    refine ⟨p^2,Finset.mem_image.mpr ⟨p,?_,rfl⟩,hdiv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hpN⟩,hp⟩
  have hinj : Set.InjOn (fun p : ℕ => p^2) P := by
    intro a ha b hb he
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) he
  have hsum : ∑ d ∈ D, (1:ℝ)/(d:ℝ) = ∑ p ∈ P, (1:ℝ)/(p:ℝ)^2 := by
    dsimp [D]
    rw [Finset.sum_image hinj]
    simp only [Nat.cast_pow]
  have H := Erdos983Intermediate.Finite.divisor_union_count_real n A2 D hA2 hD
  rw [hsum] at H
  apply H.trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => by positivity)).trans
  simpa [one_div] using Erdos983Intermediate.Finite.inverse_square_tail y n hy

set_option maxHeartbeats 1500000 in
/-- Aggregate finite deletion bound; all five sources of excluded integers are counted. -/
theorem exceptional_card_bound (n y B u K : ℕ) {v z : ℝ}
    (hy : 0 < y) (hB : 0 < B) (hv0 : 0 ≤ v) (hv1 : v < 1) (hz : 1 ≤ z) :
    ((exceptional n y B u K).card : ℝ) ≤
      B + (((Icc 1 n).filter (fun a => u < a.primeFactors.card)).card : ℝ) +
      (n:ℝ)/y + (n:ℝ)*(B:ℝ)^(-v)*(∏ p ∈ y.primesLE, (1-(p:ℝ)^(v-1))⁻¹) +
      ((n:ℝ)*(∏ p ∈ y.primesLE, (1+(z-1)/(p:ℝ))))/z^(K+1) := by
  classical
  let A0 := (Icc 1 n).filter (fun a => a ≤ B)
  let A1 := (Icc 1 n).filter (fun a => u < a.primeFactors.card)
  let A2 := (Icc 1 n).filter (fun a => ¬ Erdos983Intermediate.Finite.NoRoughSquare a y)
  let A3 := (Icc 1 n).filter (fun a => ∃ b : ℕ, B < b ∧ b ∣ a ∧ b.primeFactors ⊆ y.primesLE)
  let A4 := (Icc 1 n).filter (fun a => K < (y.primesLE.filter (fun p => p ∣ a)).card)
  have hsub : exceptional n y B u K ⊆ (((A0 ∪ A1) ∪ A2) ∪ A3) ∪ A4 := by
    intro a ha
    obtain ⟨haI,hbad⟩ := Finset.mem_filter.mp (show a ∈ (Icc 1 n).filter
      (fun a => ¬ Good a y B u K) from ha)
    by_contra hn
    simp only [Finset.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := hn
    apply hbad
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact lt_of_not_ge (fun h => h0 (Finset.mem_filter.mpr ⟨haI,h⟩))
    · exact le_of_not_gt (fun h => h1 (Finset.mem_filter.mpr ⟨haI,h⟩))
    · by_contra h
      exact h2 (Finset.mem_filter.mpr ⟨haI,h⟩)
    · intro b hdiv hsm
      exact le_of_not_gt (fun h => h3 (Finset.mem_filter.mpr ⟨haI,⟨b,h,hdiv,hsm⟩⟩))
    · exact le_of_not_gt (fun h => h4 (Finset.mem_filter.mpr ⟨haI,h⟩))
  have hcard : (exceptional n y B u K).card ≤ A0.card+A1.card+A2.card+A3.card+A4.card := by
    have H := Finset.card_le_card hsub
    have h01 := Finset.card_union_le A0 A1
    have h012 := Finset.card_union_le (A0 ∪ A1) A2
    have h0123 := Finset.card_union_le ((A0 ∪ A1) ∪ A2) A3
    have h01234 := Finset.card_union_le (((A0 ∪ A1) ∪ A2) ∪ A3) A4
    omega
  have h0 : A0.card ≤ B := by
    calc
      _ ≤ (Icc 1 B).card := Finset.card_le_card (by
        intro a ha
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1,
          (Finset.mem_filter.mp ha).2⟩)
      _ = _ := by simp
  have h2 : (A2.card : ℝ) ≤ (n:ℝ)/y := rough_square_exception_real n y hy
  have h3 : (A3.card : ℝ) ≤ (n:ℝ)*(B:ℝ)^(-v)*
      (∏ p ∈ y.primesLE, (1-(p:ℝ)^(v-1))⁻¹) := by
    have hA3 : ∀ a ∈ A3, 0 < a ∧ a ≤ n := by
      intro a ha
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      exact ⟨h.1,h.2⟩
    have hb3 : ∀ a ∈ A3, ∃ d : ℕ, B < d ∧ d ∣ a ∧ d.primeFactors ⊆ y.primesLE := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    have H := Erdos983Intermediate.Finite.smooth_divisor_exception_count n B y A3 hA3 hb3
    have Hr := Erdos983Intermediate.Finite.finite_rankin_bound B n y.primesLE hB
      (fun p hp => (Nat.mem_primesLE.mp hp).2) hv0 hv1
    exact H.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left Hr (by positivity))
  have h4 : (A4.card : ℝ) ≤ ((n:ℝ)*(∏ p ∈ y.primesLE, (1+(z-1)/(p:ℝ))))/z^(K+1) := by
    have hA4 : ∀ a ∈ A4, 0 < a ∧ a ≤ n := by
      intro a ha
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      exact ⟨h.1,h.2⟩
    have hk : ∀ a ∈ A4, K+1 ≤ (y.primesLE.filter (fun p => p ∣ a)).card := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    apply (le_div_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hz) _)).mpr
    exact Erdos983Intermediate.Finite.small_prime_tail n y.primesLE A4 (fun p hp => (Nat.mem_primesLE.mp hp).2) hz (K+1) hA4 hk
  have hcardR : ((exceptional n y B u K).card : ℝ) ≤
      (A0.card : ℝ)+(A1.card : ℝ)+(A2.card : ℝ)+(A3.card : ℝ)+(A4.card : ℝ) := by
    simpa only [Nat.cast_add] using (Nat.cast_le.mpr hcard : ((exceptional n y B u K).card : ℝ) ≤ ((A0.card+A1.card+A2.card+A3.card+A4.card : ℕ) : ℝ))
  have h0R : (A0.card : ℝ) ≤ B := Nat.cast_le.mpr h0
  change ((exceptional n y B u K).card : ℝ) ≤
    B+(A1.card : ℝ)+(n:ℝ)/y + (n:ℝ)*(B:ℝ)^(-v)*_ + (n:ℝ)*_/z^(K+1)
  exact hcardR.trans (add_le_add (add_le_add (add_le_add (add_le_add h0R le_rfl) h2) h3) h4)

end Erdos983Intermediate
