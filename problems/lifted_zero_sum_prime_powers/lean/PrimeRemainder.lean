module

public import problems.lifted_zero_sum_prime_powers.lean.PrimeLiftDefs
public import Mathlib.Tactic.Convert
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open scoped BigOperators
namespace PrimeLift

theorem equal_lift_of_equal_res {p m r : Nat} {A : Fin m → Fin r → ℤ}
    (hbad : Bad (p:=p) A) (B : Finset (Fin m))
    (hB : ∀ T : Finset (Fin m), Disjoint T B → ∃ I ⊆ B, ∑ i ∈ I, res (p:=p) A i = -(∑ i ∈ T, res (p:=p) A i))
    (P Q : Finset (Fin m)) (hP : Disjoint P B) (hQ : Disjoint Q B)
    (heq : (∑ i ∈ P, res (p:=p) A i) = ∑ i ∈ Q, res (p:=p) A i)
    (j : Fin r) : ((p:ℤ)^2) ∣ (∑ i ∈ P, A i j) - ∑ i ∈ Q, A i j := by
  obtain ⟨I,hIB,hI⟩ := hB P hP
  have hPI : Disjoint P I := hP.mono_right hIB
  have hQI : Disjoint Q I := hQ.mono_right hIB
  have hp0 : (∑ i ∈ P ∪ I, res (p:=p) A i)=0 := by
    rw [Finset.sum_union hPI,hI,add_neg_cancel]
  have hq0 : (∑ i ∈ Q ∪ I, res (p:=p) A i)=0 := by
    rw [Finset.sum_union hQI,hI,heq,add_neg_cancel]
  have hp := hbad.2 _ hp0 j
  have hq := hbad.2 _ hq0 j
  rw [Finset.sum_union hPI] at hp
  rw [Finset.sum_union hQI] at hq
  have hh := Int.dvd_sub hp hq
  convert hh using 1; omega

/-- All the unused positions inherit the stronger equal-lift property. -/
theorem unused_bound {p m r : Nat} {A : Fin m → Fin r → ℤ}
    (hbad : Bad (p:=p) A) (B : Finset (Fin m))
    (hB : ∀ T : Finset (Fin m), Disjoint T B → ∃ I ⊆ B, ∑ i ∈ I, res (p:=p) A i = -(∑ i ∈ T, res (p:=p) A i))
    (hbound : ∀ (m' r' : Nat) (D : Fin m' → Fin r' → ℤ),
       (∀ i, res (p:=p) D i ≠ 0) →
       (∀ P Q : Finset (Fin m'), (∑ i∈P,res (p:=p) D i) = (∑ i∈Q,res (p:=p) D i) →
          ∀ j, ((p:ℤ)^2) ∣ (∑ i∈P,D i j) - ∑ i∈Q,D i j) →
       m' ≤ r'*(p-1)) :
    m - B.card ≤ r*(p-1) := by
  classical
  let C := (Finset.univ : Finset (Fin m)) \ B
  let e : Fin C.card ≃ {i : Fin m // i ∈ C} :=
    Fintype.equivOfCardEq (by simp)
  let emb : Fin C.card ↪ Fin m := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  let A' : Fin C.card → Fin r → ℤ := fun i => A (emb i)
  have he (i : Fin C.card) : emb i ∉ B := by
    have hh := (e i).property
    exact (Finset.mem_sdiff.mp hh).2
  have hdis (S : Finset (Fin C.card)) : Disjoint (S.map emb) B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact he i hb
  have hn : ∀ i : Fin C.card, res (p:=p) A' i ≠ 0 := fun i => hbad.1 (emb i)
  have hEQ (P Q : Finset (Fin C.card))
      (h : (∑ i∈P,res (p:=p) A' i) = (∑ i∈Q,res (p:=p) A' i)) (j : Fin r) :
      ((p:ℤ)^2) ∣ (∑ i∈P,A' i j) - ∑ i∈Q,A' i j := by
    have hPQ : (∑ i ∈ P.map emb, res (p:=p) A i) = ∑ i ∈ Q.map emb, res (p:=p) A i := by
      rw [Finset.sum_map,Finset.sum_map]
      exact h
    have hh := equal_lift_of_equal_res hbad B hB (P.map emb) (Q.map emb) (hdis P) (hdis Q) hPQ j
    rw [Finset.sum_map,Finset.sum_map] at hh
    exact hh
  have h := hbound C.card r A' hn hEQ
  have hcard : C.card = m-B.card := by rw [show C = Finset.univ \ B from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ B)]; simp
  omega

end PrimeLift
