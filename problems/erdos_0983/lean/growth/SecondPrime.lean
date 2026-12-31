module
public import problems.erdos_0983.lean.growth.WeightBridge
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset

def secondPrime (a : ℕ) : ℕ := (a.primeFactors.erase a.maxPrimeFac).sup id

def twoSupport (y a : ℕ) : Finset ℕ := (lowSupport y a).erase (secondPrime a)

theorem factor_le_secondPrime {a p : ℕ} (hp : p∈a.primeFactors) (hne : p≠a.maxPrimeFac) :
    p≤secondPrime a := le_sup (f:=id) (mem_erase.mpr ⟨hne,hp⟩)

theorem secondPrime_le_max {a : ℕ} (ha : 0<a) : secondPrime a≤a.maxPrimeFac := by
  apply Finset.sup_le
  intro p hp
  have h := (mem_erase.mp hp).2
  exact Nat.le_maxPrimeFac ha.ne' (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)

theorem secondPrime_mem {a : ℕ} (ha : 0<secondPrime a) :
    secondPrime a∈a.primeFactors.erase a.maxPrimeFac := by
  unfold secondPrime at ha ⊢
  have hne : (a.primeFactors.erase a.maxPrimeFac).Nonempty := by
    by_contra! h
    rw [h,Finset.sup_empty] at ha
    exact (lt_irrefl 0) ha
  have H := Finset.sup_mem_of_nonempty (f:=id) hne
  simpa only [Set.image_id,Finset.mem_coe] using H

theorem lowSupport_empty_of_secondPrime {a y : ℕ} (h : secondPrime a≤y) : lowSupport y a=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpf,hyp,hne⟩ := mem_filter.mp hp
  exact (not_lt_of_ge ((factor_le_secondPrime hpf hne).trans h)) hyp

theorem twoSupport_subset {n y a : ℕ} (ha : a∈Icc 1 n) : twoSupport y a⊆roughPool n y :=
  (erase_subset _ _).trans (lowSupport_subset ha)

theorem twoSupport_card {y a u : ℕ} (h : a.primeFactors.card≤u) : (twoSupport y a).card≤u :=
  (card_le_card (erase_subset _ _)).trans (lowSupport_card h)

theorem support_insert_two {a y : ℕ} {U : Finset ℕ} (hU : twoSupport y a⊆U) :
    a.primeFactors⊆insert a.maxPrimeFac (insert (secondPrime a) (y.primesLE∪U)) := by
  intro p hp
  by_cases hp1:p=a.maxPrimeFac
  · exact mem_insert.mpr (Or.inl hp1)
  · apply mem_insert.mpr; right
    by_cases hp2:p=secondPrime a
    · exact mem_insert.mpr (Or.inl hp2)
    · apply mem_insert.mpr; right
      by_cases h : p≤y
      · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hp⟩)
      · exact mem_union_right _ (hU (mem_erase.mpr ⟨hp2,mem_filter.mpr ⟨hp,by omega,hp1⟩⟩))

#print axioms secondPrime_mem
#print axioms support_insert_two
end Erdos983Intermediate.Growth
