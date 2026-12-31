module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic

@[expose] public section

namespace Erdos983Intermediate
open Finset

/-- Literal finite question: exactly r distinct primes cover strictly more than r members. -/
def Witness (A : Finset ℕ) (r : ℕ) : Prop :=
  ∃ E : Finset ℕ, E.card = r ∧ (∀ p ∈ E, Nat.Prime p) ∧
    r < (A.filter (fun a => a.primeFactors ⊆ E)).card

def Universal (k n r : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → A.card = k → Witness A r

noncomputable def f (k n : ℕ) : ℕ := sInf {r | Universal k n r}

theorem primeFactors_subset {n a : ℕ} (ha : a ∈ Icc 1 n) :
    a.primeFactors ⊆ n.primesLE := by
  intro p hp
  obtain ⟨hpos,hle⟩ := Finset.mem_Icc.mp ha
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hle,
    Nat.prime_of_mem_primeFactors hp⟩

theorem universal_at_prime_count {k n : ℕ} (hk : n.primeCounting < k) :
    Universal k n n.primeCounting := by
  intro A hA hcard
  refine ⟨n.primesLE, Nat.primesLE_card_eq_primeCounting _, fun p hp => (Nat.mem_primesLE.mp hp).2, ?_⟩
  rw [Finset.filter_eq_self.mpr (fun a ha => primeFactors_subset (hA ha)), hcard]
  exact hk

theorem f_attains {k n : ℕ} (hk : n.primeCounting < k) : Universal k n (f k n) :=
  Nat.sInf_mem (s := {r | Universal k n r}) ⟨n.primeCounting,universal_at_prime_count hk⟩

theorem f_le {k n r : ℕ} (hr : Universal k n r) : f k n ≤ r := Nat.sInf_le hr

/-- Padding a small supporting set by primes not used already. -/
theorem witness_of_subset {A B E : Finset ℕ} {n r : ℕ}
    (hBA : B ⊆ A) (hB : r < B.card) (hE : E.card ≤ r)
    (hEn : E ⊆ n.primesLE) (hrn : r ≤ n.primeCounting)
    (h : ∀ a ∈ B, a.primeFactors ⊆ E) : Witness A r := by
  classical
  have H : r-E.card ≤ (n.primesLE \ E).card := by
    rw [Finset.card_sdiff_of_subset hEn,Nat.primesLE_card_eq_primeCounting]
    omega
  obtain ⟨R,hR,hRc⟩ := Finset.exists_subset_card_eq H
  have hd : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro a ha hr
    exact (Finset.mem_sdiff.mp (hR hr)).2 ha
  refine ⟨E ∪ R, ?_, ?_, hB.trans_le (Finset.card_le_card ?_)⟩
  · rw [Finset.card_union_of_disjoint hd,hRc]; omega
  · intro p hp
    rcases Finset.mem_union.mp hp with hi|hi
    · exact (Nat.mem_primesLE.mp (hEn hi)).2
    · exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (hR hi)).1).2
  · intro a ha
    exact Finset.mem_filter.mpr ⟨hBA ha, (h a ha).trans Finset.subset_union_left⟩

theorem witness_of_small_cover {A B E : Finset ℕ} {n r : ℕ}
    (hA : A ⊆ Icc 1 n) (hBA : B ⊆ A) (hB : r < B.card) (hE : E.card ≤ r)
    (hrn : r ≤ n.primeCounting) (h : ∀ a ∈ B, a.primeFactors ⊆ E) : Witness A r := by
  apply witness_of_subset (E := E ∩ n.primesLE) hBA hB
  · exact (Finset.card_le_card Finset.inter_subset_left).trans hE
  · exact Finset.inter_subset_right
  · exact hrn
  · intro a ha p hp
    exact Finset.mem_inter.mpr ⟨h a ha hp, primeFactors_subset (hA (hBA ha)) hp⟩

theorem witness_of_union {A B : Finset ℕ} {n r : ℕ}
    (hA : A ⊆ Icc 1 n) (hBA : B ⊆ A) (hB : r < B.card)
    (hE : (B.biUnion Nat.primeFactors).card ≤ r)
    (hrn : r ≤ n.primeCounting) : Witness A r := by
  apply witness_of_small_cover hA hBA hB hE hrn
  intro a ha p hp
  exact Finset.mem_biUnion.mpr ⟨a,ha,hp⟩

/-- All primes plus t integers with more than R distinct prime factors
defeat every putative universal bound r≤R. -/
theorem lower_bound {k n R : ℕ} (hk : n.primeCounting < k) (hR : 1 ≤ R)
    (hcnt : k - n.primeCounting ≤ ((Icc 1 n).filter (fun a => R < a.primeFactors.card)).card) :
    R < f k n := by
  classical
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq hcnt
  let A := n.primesLE ∪ T
  have hdis : Disjoint n.primesLE T := by
    rw [Finset.disjoint_left]
    intro p hp hpT
    have H := (Finset.mem_filter.mp (hT hpT)).2
    have hprime := (Nat.mem_primesLE.mp hp).2
    rw [Nat.Prime.primeFactors hprime] at H
    simp at H
    omega
  have hA : A ⊆ Icc 1 n := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp ha).2.pos,(Nat.mem_primesLE.mp ha).1⟩
    · exact (Finset.mem_filter.mp (hT ha)).1
  have hAc : A.card = k := by
    rw [show A = n.primesLE ∪ T from rfl,Finset.card_union_of_disjoint hdis,
      Nat.primesLE_card_eq_primeCounting,hTc]
    omega
  by_contra! hle
  obtain ⟨E,hEc,hEp,hE⟩ := f_attains hk A hA hAc
  have hh : A.filter (fun a => a.primeFactors ⊆ E) ⊆ E := by
    intro a ha
    obtain ⟨haA,haE⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_union.mp haA with haP|haT
    · have hprime := (Nat.mem_primesLE.mp haP).2
      rw [Nat.Prime.primeFactors hprime] at haE
      exact haE (by simp)
    · have hc := Finset.card_le_card haE
      have hh := (Finset.mem_filter.mp (hT haT)).2
      omega
  have hh' := Finset.card_le_card hh
  omega

end Erdos983Intermediate
