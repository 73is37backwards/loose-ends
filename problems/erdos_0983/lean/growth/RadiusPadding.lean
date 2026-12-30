module
public import problems.erdos_0983.lean.Core
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- Enough individual primes in the original set permit exact-radius
enlargement, adding one new covered integer per new supporting prime. -/
theorem witness_pad_individual {A:Finset ℕ} {s r:ℕ}
    (hs : s≤r) (hw : Witness A s)
    (hpr : r≤(A.filter Nat.Prime).card) : Witness A r := by
  classical
  obtain ⟨E,hEc,hEp,hEs⟩ := hw
  let Q := (A.filter Nat.Prime)\E
  have hQ : r-s≤Q.card := by
    have H' := card_le_card (inter_subset_right : A.filter Nat.Prime ∩ E ⊆ E)
    have J := card_sdiff_add_card_inter (A.filter Nat.Prime) E
    change Q.card+_=_ at J
    omega
  obtain ⟨R,hR,hRc⟩ := exists_subset_card_eq hQ
  have hd : Disjoint E R := disjoint_left.mpr (fun p hp hR' => (mem_sdiff.mp (hR hR')).2 hp)
  let C := A.filter (fun a=>a.primeFactors⊆E)
  have hCR : Disjoint C R := by
    apply disjoint_left.mpr
    intro p hp hR'
    have hpp := (mem_filter.mp (mem_sdiff.mp (hR hR')).1).2
    have H := (mem_filter.mp hp).2
    rw [hpp.primeFactors] at H
    exact (mem_sdiff.mp (hR hR')).2 (H (mem_singleton_self _))
  refine ⟨E∪R,by rw [card_union_of_disjoint hd,hEc,hRc]; omega,?_ ,?_⟩
  · intro p hp
    rcases mem_union.mp hp with H|H
    · exact hEp p H
    · exact (mem_filter.mp (mem_sdiff.mp (hR H)).1).2
  · have hsub : C∪R⊆A.filter (fun a=>a.primeFactors⊆E∪R) := by
      intro a ha
      rcases mem_union.mp ha with H|H
      · exact mem_filter.mpr ⟨(mem_filter.mp H).1,(mem_filter.mp H).2.trans subset_union_left⟩
      · have J := (mem_filter.mp (mem_sdiff.mp (hR H)).1)
        refine mem_filter.mpr ⟨J.1,?_⟩
        rw [J.2.primeFactors]
        exact singleton_subset_iff.mpr (mem_union_right _ H)
    have H := card_le_card hsub
    rw [card_union_of_disjoint hCR,hRc] at H
    change s<C.card at hEs
    omega

/-- Choose the m largest weights without requiring an explicit sorting algorithm. -/
theorem top_weight_average {α:Type*} [DecidableEq α] (Q:Finset α)
    (w:α→ℕ) {m:ℕ} (hm:m≤Q.card) :
    ∃ R⊆Q,R.card=m ∧ m*(∑ q∈Q,w q)≤Q.card*(∑ q∈R,w q) := by
  classical
  let choices := Q.powersetCard m
  have hne : choices.Nonempty := by
    obtain ⟨R,hR,hRc⟩ := exists_subset_card_eq hm
    exact ⟨R,mem_powersetCard.mpr ⟨hR,hRc⟩⟩
  obtain ⟨R,hR',hmax⟩ := exists_max_image choices (fun R=>∑ q∈R,w q) hne
  obtain ⟨hR,hRc⟩ := mem_powersetCard.mp hR'
  have horder : ∀ a∈R,∀ b∈Q\R,w b≤w a := by
    intro a ha b hb
    let T := insert b (R.erase a)
    have hb' := mem_sdiff.mp hb
    have hT : T∈choices := by
      apply mem_powersetCard.mpr
      refine ⟨insert_subset hb'.1 ((erase_subset _ _).trans hR),?_⟩
      dsimp [T]
      rw [card_insert_of_notMem (fun H=>hb'.2 ((erase_subset _ _) H)),card_erase_of_mem ha,hRc]
      have hp := card_pos.mpr ⟨a,ha⟩
      omega
    have H := hmax T hT
    dsimp [T] at H
    rw [sum_insert (fun H=>hb'.2 ((erase_subset _ _) H))] at H
    have J := sum_erase_add R w ha
    omega
  have H : R.card*(∑ q∈Q\R,w q)≤(Q\R).card*(∑ q∈R,w q) := by
    calc
      _=∑ a∈R,∑ b∈Q\R,w b := by simp
      _≤∑ a∈R,∑ b∈Q\R,w a := sum_le_sum (fun a ha=>sum_le_sum (fun b hb=>horder a ha b hb))
      _=∑ a∈R,(Q\R).card*w a := by
        apply sum_congr rfl
        intro a ha
        simp
      _=_ := by rw [←mul_sum]
  have hS := sum_sdiff hR (f:=w)
  have hC := card_sdiff_of_subset hR
  refine ⟨R,hR,hRc,?_⟩
  rw [hC,hRc] at H
  have hmC := Nat.sub_add_cancel hm
  have H1 := congrArg (fun x:ℕ=>m*x) hS
  have H2 := congrArg (fun x:ℕ=>x*(∑ q∈R,w q)) hmC
  nlinarith only [H,H1,H2]

/-- Every member of a one-rough-prime class is supported by a fixed small
set and one frequency label. A label 0 for smooth members is harmless. -/
theorem one_rough_average_witness {A C W Q:Finset ℕ} {n r:ℕ} (g:ℕ→ℕ)
    (hA:A⊆Icc 1 n) (hCA:C⊆A)
    (hsupp:∀ a∈C,a.primeFactors⊆insert (g a) W)
    (hlabel:∀ a∈C,g a∈Q)
    (hW:W.card≤r) (hrn:r≤n.primeCounting)
    (hC:r<C.card) (havg:Q.card*r<(r-W.card)*C.card) : Witness A r := by
  classical
  by_cases h : Q.card≤r-W.card
  · apply witness_of_small_cover (E:=W∪Q) hA hCA hC
      (by have := card_union_le W Q; omega) hrn
    intro a ha p hp
    rcases mem_insert.mp (hsupp a ha hp) with H|H
    · exact mem_union_right _ (H ▸ hlabel a ha)
    · exact mem_union_left _ H
  · let w := fun q:ℕ=>(C.filter (fun a=>g a=q)).card
    have hw : ∑ q∈Q,w q=C.card := (card_eq_sum_card_fiberwise hlabel).symm
    obtain ⟨R,hR,hRc,havg'⟩ := top_weight_average Q w (le_of_not_ge h)
    let D := C.filter (fun a=>g a∈R)
    have hDc : D.card=∑ q∈R,w q := by
      rw [sum_card_fiberwise_eq_card_filter]
    have hDr : r<D.card := by
      rw [hw,←hDc] at havg'
      by_contra! hno
      have J := Nat.mul_le_mul_left Q.card hno
      omega
    apply witness_of_small_cover (E:=W∪R) hA (filter_subset _ _ |>.trans hCA) hDr
      (by have := card_union_le W R; omega) hrn
    intro a ha p hp
    obtain ⟨ha',haR⟩ := mem_filter.mp ha
    rcases mem_insert.mp (hsupp a ha' hp) with H|H
    · exact mem_union_right _ (H ▸ haR)
    · exact mem_union_left _ H

#print axioms witness_pad_individual
#print axioms one_rough_average_witness
end Erdos983Intermediate.Growth
