module

public import problems.erdos_0983.lean.phase.Support
public import problems.erdos_0983.lean.phase.Rectangular
@[expose] public section

namespace Erdos983Intermediate.Phase
open Finset
open scoped BigOperators

noncomputable def phaseBad (n y u K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (fun a => ¬ WeakGood a y u K)

private theorem two_witness_phase (A A' : Finset ℕ) {n y u r s t m D Lb : ℕ}
    (hy : 0<y) (hs : 0<s) (ht : 0<t) (hm : 0<m) (hD : 0<D)
    (hstbudget : u+s+t≤r) (hstenough : r<s*t)
    (hrn : r≤n.primeCounting)
    (hcap : (Nat.log 2 (4*n))^2*(4*n) ≤ m*D)
    (hcardM : 8*D*s ≤ Lb)
    (hcardN : 4*D*((t-1)*(8*D)^s+1) ≤ Lb)
    (hband : ∀ P : ℕ, y ≤ P → P ≤ n/y →
      Lb ≤ Nat.primeCounting' (2*P)-Nat.primeCounting' P)
    (hA : A⊆Icc 1 n) (hA' : A'⊆A)
    (hrep : ∀ a∈A', TwoRep a y u) (hlarge : m≤A'.card) :
    Witness A r := by
  obtain ⟨b,X,Y,T,hb,hu,hX,hY,_,hT,hden,hEdge,hXprime,hYprime⟩ :=
    Erdos983Intermediate.Finite.dyadic_dense_cell_rep A' hy
      (fun a ha => ⟨(Finset.mem_Icc.mp (hA (hA' ha))).2,hrep a ha⟩)
      (Finset.card_pos.mp (by omega)) hband
  have H := (Nat.mul_le_mul_right (X.card*Y.card) hlarge).trans hden
  have J := H.trans (Nat.mul_le_mul_left T.card hcap)
  have hD' : X.card*Y.card ≤ D*T.card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using J
  have hEdges := Erdos983Intermediate.Finite.ordered_product_edge_card_le A' X Y T b hT
    (fun e he => ⟨(hEdge e he).1,(hEdge e he).2.2.2⟩)
  have hEdges' : T.card ≤ ∑ q ∈ Y, (X.filter (fun p => p < q ∧ b*p*q ∈ A)).card := by
    apply hEdges.trans
    apply Finset.sum_le_sum
    intro q hq
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpX,hpq,ha⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpX,hpq,hA' ha⟩
  have hden' := hD'.trans (Nat.mul_le_mul_left D hEdges')
  obtain ⟨U,hUX,hUc,V,hVY,hVc,hComplete⟩ :=
    Erdos983Intermediate.Rectangular.exists_rectangular_biclique_of_density X Y (fun p q => p < q ∧ b*p*q ∈ A)
      D s t hD hs ht (hcardM.trans hX) (hcardN.trans hY) hden'
  obtain ⟨B',S,hBA,hBc,_,hSc,hcover⟩ :=
    Erdos983Intermediate.Finite.two_prime_grid A U V hb
      (fun p hp => hXprime p (hUX hp)) (fun q hq => hYprime q (hVY hq))
      (fun p hp q hq => (hComplete p hp q hq).1)
      (fun p hp q hq => (hComplete p hp q hq).2)
  apply witness_of_small_cover hA hBA ?_ ?_ hrn hcover
  · rw [hBc,hUc,hVc]
    exact hstenough
  · rw [hUc,hVc] at hSc
    omega


/-- Upper bound using only two prime-factor exceptions. Wholly smooth integers
and single-rough-prime fibers are counted by their supports, not by their sizes. -/
theorem finite_upper_phase {n k y u K r j s t m E D Lb T : ℕ}
    (hy : 0<y) (hj : 0<j) (hs : 0<s) (ht : 0<t) (hm : 0<m)
    (hD : 0<D)
    (hjbudget : j+2*K≤r) (hjenough : r+1≤2*j) (hkr : K+1≤r)
    (hstbudget : u+s+t≤r) (hstenough : r<s*t)
    (hrn : r≤n.primeCounting)
    (hbad : (phaseBad n y u K).card≤E)
    (hT : (y+1)^(K+1)≤T)
    (hsize : n.primeCounting+j*r*T^3+m+E+r*T≤k)
    (hcap : (Nat.log 2 (4*n))^2*(4*n)≤m*D)
    (hcardM : 8*D*s≤Lb) (hcardN : 4*D*((t-1)*(8*D)^s+1)≤Lb)
    (hband : ∀ P : ℕ, y≤P → P≤n/y →
      Lb≤Nat.primeCounting' (2*P)-Nat.primeCounting' P) :
    Universal k n r := by
  classical
  intro A hA hcard
  by_contra hnw
  let G := A.filter (fun a => WeakGood a y u K)
  let X := G.filter (fun a => TwoRep a y u)
  let Z := G.filter (fun a => ¬ TwoRep a y u)
  let H := Z.filter (fun a => a.primeFactors∈supports y K)
  let Y := Z.filter (fun a => a.primeFactors∉supports y K)
  have hGsub : G⊆A := Finset.filter_subset _ _
  have hXsub : X⊆A := (Finset.filter_subset _ _).trans hGsub
  have hZsub : Z⊆A := (Finset.filter_subset _ _).trans hGsub
  have hHsub : H⊆A := (Finset.filter_subset _ _).trans hZsub
  have hYsub : Y⊆A := (Finset.filter_subset _ _).trans hZsub
  have hXZ : X ∪ Z = G := by
    ext a
    simp [X,Z]
    tauto
  have hHY : H ∪ Y = Z := by
    ext a
    simp [H,Y]
    tauto
  have hXZdis : Disjoint X Z := by
    rw [Finset.disjoint_left]
    intro a hx hz
    exact (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hx).2
  have hHYdis : Disjoint H Y := by
    rw [Finset.disjoint_left]
    intro a hh hy'
    exact (Finset.mem_filter.mp hy').2 (Finset.mem_filter.mp hh).2
  have hGunion : G ∪ A.filter (fun a => ¬ WeakGood a y u K) = A := by
    ext a
    simp [G]
    tauto
  have hGdis : Disjoint G (A.filter (fun a => ¬ WeakGood a y u K)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hAbad : (A.filter (fun a => ¬ WeakGood a y u K)).card≤E := by
    apply le_trans (Finset.card_le_card ?_) hbad
    intro a ha
    exact Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have hcount : X.card+H.card+Y.card+(A.filter (fun a => ¬ WeakGood a y u K)).card=k := by
    rw [Nat.add_assoc X.card H.card Y.card,← Finset.card_union_of_disjoint hHYdis,hHY,
      ← Finset.card_union_of_disjoint hXZdis,hXZ,← Finset.card_union_of_disjoint hGdis,hGunion,hcard]
  have hCT : (supports y K).card≤T := (support_card_bound y K hy).trans hT
  have hHcard : H.card≤r*T :=
    (smooth_card_le hA hHsub hnw (by omega) hrn (fun a ha => (Finset.mem_filter.mp ha).2)).trans
      (Nat.mul_le_mul_left r hCT)
  by_cases hx : m≤X.card
  · exact hnw (two_witness_phase A X hy hs ht hm hD hstbudget hstenough hrn hcap hcardM hcardN hband
      hA hXsub (fun a ha => (Finset.mem_filter.mp ha).2) hx)
  · have hYrep : ∀ a∈Y, RoughOne a y := by
      intro a ha
      have haZ := (Finset.mem_filter.mp ha).1
      have haG := (Finset.mem_filter.mp haZ).1
      have ha0 : 0<a := (Finset.mem_Icc.mp (hA (hYsub ha))).1
      exact ((weak_classify ha0 (Finset.mem_filter.mp haG).2).resolve_left
        (Finset.mem_filter.mp haZ).2).resolve_left (Finset.mem_filter.mp ha).2
    have hex : ∀ a : ℕ, ∃ q : ℕ, a∈Y → Nat.Prime q ∧ y<q ∧ q∈a.primeFactors ∧
        a.primeFactors⊆insert q (smallSupport a y) := by
      intro a
      by_cases ha : a∈Y
      · obtain ⟨q,hq⟩ := hYrep a ha
        exact ⟨q,fun _ => hq⟩
      · exact ⟨0,fun h => False.elim (ha h)⟩
    choose g hg using hex
    have hg' : ∀ a∈Y, g a∈n.primesLE := fun a ha => primeFactors_subset (hA (hYsub ha)) (hg a ha).2.2.1
    have hb' : ∀ a∈Y, smallSupport a y∈supports y K := by
      intro a ha
      exact smallSupport_mem (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hlarge : n.primeCounting+j*r*(supports y K).card^3≤Y.card := by
      have Hbound : j*r*(supports y K).card^3≤j*r*T^3 :=
        Nat.mul_le_mul_left (j*r) (Nat.pow_le_pow_left hCT _)
      omega
    exact hnw (Erdos983Intermediate.Finite.one_large_support_witness A Y n.primesLE (supports y K)
      g (fun a => smallSupport a y) hA hYsub hrn hg' hb' (fun a ha => (hg a ha).2.2.2)
      (supports_nonempty y K) hj (by simpa only [Nat.primesLE_card_eq_primeCounting] using hlarge)
      (fun z hz => (Finset.mem_filter.mp hz).2) hkr hjbudget hjenough)

end Erdos983Intermediate.Phase
