module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

def roughPrimes (n y : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => y < p)

def Smooth (n y : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ≤ y

def NoRoughSquare (n y : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → y < p → ¬ p^2 ∣ n

theorem smooth_iff_rough_empty (n y : ℕ) : Smooth n y ↔ roughPrimes n y = ∅ := by
  simp [Smooth, roughPrimes, Finset.filter_eq_empty_iff, not_lt]

/-- Unique large prime factor with no large square divides once and leaves a smooth cofactor. -/
theorem one_rough_factor {n y : ℕ} (hn : 0 < n)
    (hc : (roughPrimes n y).card = 1) (hs : NoRoughSquare n y) :
    ∃ q b : ℕ, q.Prime ∧ y < q ∧ 0 < b ∧ n = b*q ∧ Smooth b y ∧
      (∀ p : ℕ, p.Prime → y < p → p ∣ n → p = q) := by
  classical
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
  have hqm : q ∈ roughPrimes n y := by rw [hq]; simp
  obtain ⟨hqf, hyq⟩ := Finset.mem_filter.mp hqm
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqf
  obtain ⟨b, hb⟩ := hqd
  rw [Nat.mul_comm] at hb
  have hbpos : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hb; omega
  have huniq : ∀ p : ℕ, p.Prime → y < p → p ∣ n → p = q := by
    intro p hp hpy hpd
    have H := Finset.mem_filter.mpr ⟨hp.mem_primeFactors hpd hn.ne', hpy⟩
    change p ∈ roughPrimes n y at H
    simpa [hq] using H
  refine ⟨q,b,hqp,hyq,hbpos,hb,?_,huniq⟩
  unfold Smooth
  intro p hp
  by_contra! hpy
  obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hpn : p ∣ n := hpd.trans (hb ▸ dvd_mul_right b q)
  have heq := huniq p hpp hpy hpn
  subst p
  have hsq : q^2 ∣ n := by
    obtain ⟨c,hc⟩ := hpd
    use c
    rw [hb,hc]
    ring
  exact hs q hqp hyq hsq

/-- Two distinct large prime factors admit an ordered product decomposition,
with all cofactor primes among the original primes. -/
theorem two_rough_factors {n y : ℕ} (hn : 0 < n)
    (hc : 2 ≤ (roughPrimes n y).card) :
    ∃ p q b : ℕ, p.Prime ∧ q.Prime ∧ y < p ∧ p < q ∧ 0 < b ∧
      n = b*p*q ∧ b.primeFactors ⊆ n.primeFactors ∧
      b.primeFactors.card ≤ n.primeFactors.card := by
  classical
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (show 1 < (roughPrimes n y).card by omega)
  have sorted : ∃ p q : ℕ, p ∈ roughPrimes n y ∧ q ∈ roughPrimes n y ∧ p < q := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u,v,hu,hv,h⟩
    · exact ⟨v,u,hv,hu,h⟩
  obtain ⟨p,q,hp,hq,hpq⟩ := sorted
  obtain ⟨hpf,hyp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqf,hyq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hpf
  obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hqf
  have hdiv : p*q ∣ n := Nat.Prime.dvd_mul_of_dvd_ne hpq.ne hpp hqp hpd hqd
  obtain ⟨b,hb⟩ := hdiv
  have hbe : n = b*p*q := by rw [hb]; ring
  have hbpos : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hb; omega
  have hbd : b ∣ n := by rw [hb]; exact dvd_mul_left b (p*q)
  have hsub := Nat.primeFactors_mono hbd hn.ne'
  exact ⟨p,q,b,hpp,hqp,hyp,hpq,hbpos,hbe,hsub,Finset.card_le_card hsub⟩

end Erdos983Intermediate.Finite
