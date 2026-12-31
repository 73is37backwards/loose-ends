module
public import problems.erdos_0983.lean.growth.HypergraphBound
public import problems.erdos_0983.lean.Core
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- Replace all prime singletons in P by a sparse family of squarefree
products, and retain every prime outside P. -/
theorem hypergraph_product_lower {n d t r : ℕ} (ht:0<t) (hd:2≤d)
    (P : Finset ℕ) (E : Finset (Finset ℕ)) (hP : P⊆n.primesLE)
    (hE : ∀ e∈E, e⊆P ∧ e.card=d ∧ (∏ p∈e,p)≤n)
    (hN:0<E.card) (hT:t+P.card≤E.card)
    (hB : (Real.exp 1)^2 * (t+P.card:ℕ) * P.card * (r:ℝ)^(d-2) / ((d.factorial:ℝ)*E.card) ≤ 1/2) :
    r < f (n.primeCounting+t) n := by
  classical
  obtain ⟨F,hFE,hFc,hSparse⟩ := hypergraph_sparse_subset P E d (t+P.card) r
    (fun e he => ⟨(hE e he).1,(hE e he).2.1⟩) hN hT (hypergraph_bound_of_small hN hd hB)
  let prod : Finset ℕ → ℕ := fun e => ∏ p∈e,p
  let X := F.image prod
  let R := n.primesLE\P
  let A := R∪X
  have hPrime (e : Finset ℕ) (he : e∈F) : ∀ p∈e,Nat.Prime p :=
    fun p hp => (Nat.mem_primesLE.mp (hP ((hE e (hFE he)).1 hp))).2
  have hProd (e : Finset ℕ) (he : e∈F) : (prod e).primeFactors=e := Nat.primeFactors_prod (hPrime e he)
  have hInj : Set.InjOn prod F := by
    intro e he g hg heq
    have H := congrArg Nat.primeFactors heq
    rw [hProd e he,hProd g hg] at H
    exact H
  have hXc : X.card=F.card := Finset.card_image_of_injOn hInj
  have hRX : Disjoint R X := by
    apply Finset.disjoint_left.mpr
    intro p hp hx
    obtain ⟨e,he,hp'⟩ := Finset.mem_image.mp hx
    have H := hProd e he
    rw [hp',Nat.Prime.primeFactors (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2] at H
    have Hc := congrArg Finset.card H
    rw [Finset.card_singleton,(hE e (hFE he)).2.1] at Hc
    omega
  have hA : A⊆Icc 1 n := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · have hp := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp ha).1
      exact Finset.mem_Icc.mpr ⟨hp.2.pos,hp.1⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun p hp => (hPrime e he p hp).pos),(hE e (hFE he)).2.2⟩
  have hAc : A.card=n.primeCounting+t := by
    rw [show A=R∪X from rfl,Finset.card_union_of_disjoint hRX,hXc,hFc]
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hP,Nat.primesLE_card_eq_primeCounting]
    have hp := Finset.card_le_card hP
    rw [Nat.primesLE_card_eq_primeCounting] at hp
    omega
  by_contra! hle
  obtain ⟨W,hWc,hWp,hW⟩ := f_attains (show n.primeCounting<n.primeCounting+t by omega) A hA hAc
  let U := W∩P
  have hUP : U⊆P := Finset.inter_subset_right
  have hUW : U⊆W := Finset.inter_subset_left
  have hUr : U.card≤r := by have H := Finset.card_le_card hUW; omega
  let G := F.filter (fun e => e⊆U)
  have hGc : G.card≤U.card := hSparse U hUP hUr
  have hcover : A.filter (fun a => a.primeFactors⊆W) ⊆ (W\P)∪(G.image prod) := by
    intro a ha
    obtain ⟨haA,haW⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_union.mp haA with haR|haX
    · have hp := Finset.mem_sdiff.mp haR
      rw [Nat.Prime.primeFactors (Nat.mem_primesLE.mp hp.1).2] at haW
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haW (Finset.mem_singleton_self _),hp.2⟩)
    · obtain ⟨e,he,hae⟩ := Finset.mem_image.mp haX
      rw [←hae,hProd e he] at haW
      have heU : e⊆U := fun p hp => Finset.mem_inter.mpr ⟨haW hp,(hE e (hFE he)).1 hp⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,heU⟩,hae⟩)
  have hbound : (A.filter (fun a => a.primeFactors⊆W)).card ≤ W.card := by
    calc
      _ ≤ ((W\P)∪(G.image prod)).card := Finset.card_le_card hcover
      _ ≤ (W\P).card+(G.image prod).card := Finset.card_union_le _ _
      _ ≤ (W\P).card+G.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ (W\P).card+U.card := Nat.add_le_add_left hGc _
      _ = W.card := by
        dsimp [U]
        exact Finset.card_sdiff_add_card_inter _ _
  omega

end Erdos983Intermediate.Growth
