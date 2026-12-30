module

public import problems.erdos_0983.lean.Core
public import problems.erdos_0983.lean.FactorSplit
public import problems.erdos_0983.lean.OneLarge
public import problems.erdos_0983.lean.Biclique
public import problems.erdos_0983.lean.Cells
@[expose] public section

namespace Erdos983Intermediate
open Finset
open scoped BigOperators

/-- A dense prime-product cell supplies an exact witness in the original problem. -/
theorem witness_of_dense_cell (A L R : Finset ℕ) {n r b h d G K : ℕ}
    (hA : A ⊆ Icc 1 n) (hb : b ≠ 0)
    (hL : ∀ p ∈ L, Nat.Prime p) (hR : ∀ q ∈ R, Nat.Prime q)
    (hLpos : 0 < L.card)
    (hdensity : d * R.card + L.card * G ≤
      ∑ q ∈ R, (L.filter (fun p => p < q ∧ b*p*q ∈ A)).card)
    (hchoose : (h-1)*L.card^h < G*(d+1-h)^h)
    (hbK : b.primeFactors.card ≤ K) (hbudget : K + h + h ≤ r)
    (henough : r < h*h) (hrn : r ≤ n.primeCounting) : Witness A r := by
  obtain ⟨S,hSL,hSc,T,hTR,hTc,hE⟩ :=
    Erdos983Intermediate.Biclique.exists_biclique_of_count L R (fun p q => p < q ∧ b*p*q ∈ A)
      h d G hLpos hdensity (Erdos983Intermediate.Biclique.choose_threshold_of_power L.card G d h hchoose)
  obtain ⟨B,E,hBA,hBc,_,hEc,hcover⟩ :=
    Erdos983Intermediate.Finite.two_prime_grid A S T hb
      (fun p hp => hL p (hSL hp)) (fun q hq => hR q (hTR hq))
      (fun p hp q hq => (hE p hp q hq).1) (fun p hp q hq => (hE p hp q hq).2)
  apply witness_of_small_cover hA hBA ?_ ?_ hrn hcover
  · rw [hBc,hSc,hTc]; exact henough
  · rw [hSc,hTc] at hEc
    omega

/-- In a large single-prime class, common cofactors give an exact witness. -/
theorem witness_of_one_large (A A' C : Finset ℕ) (g b : ℕ → ℕ)
    {n r h K : ℕ} (hA : A ⊆ Icc 1 n) (hA' : A' ⊆ A)
    (hg : ∀ a ∈ A', g a ∈ n.primesLE) (hb : ∀ a ∈ A', b a ∈ C)
    (hpos : ∀ z ∈ C, 0 < z) (hprod : ∀ a ∈ A', a = g a * b a)
    (hC : C.Nonempty) (hh : 0 < h)
    (hlarge : n.primeCounting + h*C.card^3 ≤ A'.card)
    (hsmall : ∀ z ∈ C, z.primeFactors.card ≤ K)
    (hbudget : h + 2*K ≤ r) (henough : r+1 ≤ 2*h)
    (hrn : r ≤ n.primeCounting) : Witness A r := by
  obtain ⟨B,hBA,hBc,hE⟩ := Erdos983Intermediate.Finite.one_large_product_witness A' n.primesLE C g b
    hg hb (fun q hq => (Nat.mem_primesLE.mp hq).2) hpos hprod hC hh
    (by simpa only [Nat.primesLE_card_eq_primeCounting] using hlarge)
    hsmall hbudget henough
  exact witness_of_union hA (hBA.trans hA') (by omega) hE hrn

end Erdos983Intermediate

namespace Erdos983Intermediate
open Finset
def Good (a y B u K : ℕ) : Prop :=
  B < a ∧ a.primeFactors.card ≤ u ∧ Erdos983Intermediate.Finite.NoRoughSquare a y ∧
  (∀ b : ℕ, b ∣ a → b.primeFactors ⊆ y.primesLE → b ≤ B) ∧
  (y.primesLE.filter (fun p => p ∣ a)).card ≤ K

theorem classify_good {a y B u K : ℕ} (h : Good a y B u K) :
    (∃ p q b : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ y < p ∧ p < q ∧
      0 < b ∧ a = b*p*q ∧ b.primeFactors.card ≤ u) ∨
    (∃ q b : ℕ, Nat.Prime q ∧ y < q ∧ 0 < b ∧ b ≤ B ∧ a = q*b ∧
      b.primeFactors.card ≤ K) := by
  obtain ⟨ha,hu,hs,hb,hm⟩ := h
  have ha0 : 0 < a := by omega
  by_cases H : 2 ≤ (Erdos983Intermediate.Finite.roughPrimes a y).card
  · obtain ⟨p,q,b,hp,hq,hyp,hpq,hbpos,he,_,hc⟩ := Erdos983Intermediate.Finite.two_rough_factors ha0 H
    exact Or.inl ⟨p,q,b,hp,hq,hyp,hpq,hbpos,he,hc.trans hu⟩
  · have Hpos : 0 < (Erdos983Intermediate.Finite.roughPrimes a y).card := by
      by_contra! h0
      have hsm := (Erdos983Intermediate.Finite.smooth_iff_rough_empty a y).mpr
        (Finset.card_eq_zero.mp (by omega))
      have hs' : a.primeFactors ⊆ y.primesLE := fun p hp =>
        Nat.mem_primesLE.mpr ⟨hsm p hp,Nat.prime_of_mem_primeFactors hp⟩
      have H' := hb a dvd_rfl hs'
      omega
    obtain ⟨q,b,hq,hyq,hbpos,he,hsm,_⟩ := Erdos983Intermediate.Finite.one_rough_factor ha0 (by omega) hs
    have Hs : b.primeFactors ⊆ y.primesLE := fun p hp =>
      Nat.mem_primesLE.mpr ⟨hsm p hp,Nat.prime_of_mem_primeFactors hp⟩
    have hbdvd : b ∣ a := he ▸ dvd_mul_right b q
    have hB := hb b hbdvd Hs
    have hcard : b.primeFactors.card ≤ K := by
      apply (Finset.card_le_card ?_).trans hm
      intro p hp
      exact Finset.mem_filter.mpr ⟨Hs hp,(Nat.dvd_of_mem_primeFactors hp).trans hbdvd⟩
    exact Or.inr ⟨q,b,hq,hyq,hbpos,hB,by simpa [Nat.mul_comm] using he,hcard⟩
end Erdos983Intermediate

namespace Erdos983Intermediate
open Finset
def TwoRep (a y u : ℕ) : Prop :=
  ∃ p q b : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ y < p ∧ p < q ∧
      0 < b ∧ a = b*p*q ∧ b.primeFactors.card ≤ u

def OneRep (a y B K : ℕ) : Prop :=
  ∃ q b : ℕ, Nat.Prime q ∧ y < q ∧ 0 < b ∧ b ≤ B ∧ a = q*b ∧
      b.primeFactors.card ≤ K

theorem classify_good_rep {a y B u K : ℕ} (h : Good a y B u K) :
    TwoRep a y u ∨ OneRep a y B K := classify_good h

noncomputable def exceptional (n y B u K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (fun a => ¬ Good a y B u K)

theorem one_large_from_rep (A A' : Finset ℕ) {n y B K r j : ℕ}
    (hA : A ⊆ Icc 1 n) (hA' : A' ⊆ A)
    (hrep : ∀ a ∈ A', OneRep a y B K)
    (hB : 0 < B) (hj : 0 < j) (hlarge : n.primeCounting + j*B^3 ≤ A'.card)
    (hbudget : j+2*K ≤ r) (henough : r+1 ≤ 2*j) (hrn : r ≤ n.primeCounting) :
    Witness A r := by
  classical
  let C := (Icc 1 B).filter (fun a => a.primeFactors.card ≤ K)
  have hC : C.Nonempty := by
    refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
    simp
  have hpos : ∀ z ∈ C, 0 < z := fun z hz => by
    have H := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega
  have hsmall : ∀ z ∈ C, z.primeFactors.card ≤ K := fun z hz => (Finset.mem_filter.mp hz).2
  have hCcard : C.card ≤ B := by
    apply (Finset.card_filter_le _ _).trans
    simp
  have hex : ∀ a : ℕ, ∃ q b : ℕ, a ∈ A' →
      Nat.Prime q ∧ y < q ∧ 0 < b ∧ b ≤ B ∧ a = q*b ∧ b.primeFactors.card ≤ K := by
    intro a
    by_cases ha : a ∈ A'
    · obtain ⟨q,b,h⟩ := hrep a ha
      exact ⟨q,b,fun _ => h⟩
    · exact ⟨2,1,fun h => False.elim (ha h)⟩
  choose q b hqb using hex
  have hg : ∀ a ∈ A', q a ∈ n.primesLE := by
    intro a ha
    obtain ⟨hp,_,hb,_,he,_⟩ := hqb a ha
    apply Nat.mem_primesLE.mpr
    refine ⟨?_,hp⟩
    have H := (Finset.mem_Icc.mp (hA (hA' ha))).2
    have Hd : q a ∣ a := Eq.mpr (congrArg (fun x => q a ∣ x) he) (dvd_mul_right (q a) (b a))
    exact (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp (hA (hA' ha))).1; omega) Hd).trans H
  have hb : ∀ a ∈ A', b a ∈ C := by
    intro a ha
    obtain ⟨_,_,hb,hB',_,hc⟩ := hqb a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hB'⟩,hc⟩
  have hprod : ∀ a ∈ A', a = q a*b a := fun a ha => (hqb a ha).2.2.2.2.1
  apply witness_of_one_large A A' C q b hA hA' hg hb hpos hprod hC hj _ hsmall hbudget henough hrn
  apply le_trans _ hlarge
  exact Nat.add_le_add_left (Nat.mul_le_mul_left j (Nat.pow_le_pow_left hCcard 3)) _

/-- Exceptional deletion and a two-type partition, all in the finite source interval.
If the two-prime class is too small, the remaining class has the desired excess. -/
theorem finite_upper_by_cases {n k y B u K r j m E : ℕ}
    (hB : 0 < B) (hj : 0 < j) (hbudget : j+2*K ≤ r)
    (henough : r+1 ≤ 2*j) (hrn : r ≤ n.primeCounting)
    (hbad : (exceptional n y B u K).card ≤ E)
    (hsize : n.primeCounting + j*B^3 + m + E ≤ k)
    (htwo : ∀ A A' : Finset ℕ, A ⊆ Icc 1 n → A' ⊆ A →
      (∀ a ∈ A', TwoRep a y u) → m ≤ A'.card → Witness A r) :
    Universal k n r := by
  classical
  intro A hA hcard
  let G := A.filter (fun a => Good a y B u K)
  let X := G.filter (fun a => TwoRep a y u)
  let Y := G.filter (fun a => ¬ TwoRep a y u)
  have hGsub : G ⊆ A := Finset.filter_subset _ _
  have hXsub : X ⊆ A := (Finset.filter_subset _ _).trans hGsub
  have hYsub : Y ⊆ A := (Finset.filter_subset _ _).trans hGsub
  have hdis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro a hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hXY : X ∪ Y = G := by
    ext a
    simp [X,Y]
    tauto
  have hAdec : G ∪ A.filter (fun a => ¬ Good a y B u K) = A := by
    ext a
    simp [G]
    tauto
  have hAdis : Disjoint G (A.filter (fun a => ¬ Good a y B u K)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hAbad : (A.filter (fun a => ¬ Good a y B u K)).card ≤ E := by
    apply le_trans (Finset.card_le_card ?_) hbad
    intro a ha
    exact Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have hcount : X.card + Y.card + (A.filter (fun a => ¬ Good a y B u K)).card = k := by
    rw [← Finset.card_union_of_disjoint hdis,hXY,← Finset.card_union_of_disjoint hAdis,hAdec,hcard]
  by_cases hx : m ≤ X.card
  · exact htwo A X hA hXsub (fun a ha => (Finset.mem_filter.mp ha).2) hx
  · apply one_large_from_rep (y := y) A Y hA hYsub ?_ hB hj (by omega) hbudget henough hrn
    intro a ha
    exact (classify_good_rep (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2).resolve_left
      (Finset.mem_filter.mp ha).2

end Erdos983Intermediate

namespace Erdos983Intermediate
open Finset
open scoped BigOperators

theorem finite_upper {n k y B u K r j h m E D Lb : ℕ}
    (hy : 0 < y) (hB : 0 < B) (hj : 0 < j) (hh : 0 < h) (hm : 0 < m)
    (hD : 0 < D)
    (hjbudget : j+2*K ≤ r) (hjenough : r+1 ≤ 2*j)
    (hhbudget : u+h+h ≤ r) (hhenough : r < h*h)
    (hrn : r ≤ n.primeCounting)
    (hbad : (exceptional n y B u K).card ≤ E)
    (hsize : n.primeCounting+j*B^3+m+E ≤ k)
    (hcap : (Nat.log 2 (4*n))^2*(4*n) ≤ m*D)
    (hcardM : 8*D*h ≤ Lb)
    (hcardN : 4*D*((h-1)*(8*D)^h+1) ≤ Lb)
    (hband : ∀ P : ℕ, y ≤ P → P ≤ n/y →
      Lb ≤ Nat.primeCounting' (2*P)-Nat.primeCounting' P) :
    Universal k n r := by
  apply finite_upper_by_cases hB hj hjbudget hjenough hrn hbad hsize
  intro A A' hA hA' hrep hlarge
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
  obtain ⟨d,G,hd,hchoose⟩ := density_gate hD hh (hcardM.trans hX) (hcardN.trans hY) hden'
  have hXpos : 0 < X.card := by
    have H := Nat.mul_pos (Nat.mul_pos (show 0<8 by decide) hD) hh
    omega
  exact witness_of_dense_cell A X Y hA hb hXprime hYprime hXpos hd hchoose hu
    hhbudget hhenough hrn

end Erdos983Intermediate
