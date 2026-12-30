module
public import problems.dense_cyclic_sums.lean.PairFamilyExtension

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

omit [Fintype G] in
/-- The signed partner families obtained after marking are disjoint globally,
using the literal injective partner maps at each index. -/
theorem signed_retained_disjoint {ell : ℕ} (X Y Z : Finset G) (param : Fin ell→G×G)
    (ω : Marking (PartnerVertex G) (Fin ell)) :
    PairFamilyDisjoint (fun ij : Fin ell×Fin 3 => retainedPairs ω ij.1
      (signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2)) := by
  intro ij kl ab cd hab hcd hne
  have hinj : ∀ i j j' (ab cd : PartnerVertex G×PartnerVertex G),
      ab∈signedPartnerPairs X Y Z (param i).1 (param i).2 j →
      cd∈signedPartnerPairs X Y Z (param i).1 (param i).2 j' →
      (ab.1=cd.1 ∨ ab.2=cd.2) → j=j' ∧ ab=cd := by
    intro i j j' a b ha hb h
    exact signedPartnerPairs_inj ha hb h
  apply retainedPairs_disjoint (fun i j => signedPartnerPairs X Y Z (param i).1 (param i).2 j)
    hinj hab hcd
  rintro ⟨h1,h2,h3⟩
  exact hne.elim (fun h => h (Prod.ext h1 h2)) (fun h => h h3)

/-- Extend all marked families to 7*m disjoint partner pairs and select the
2*m flexible pairs in each family, keeping the originally retained ones. -/
theorem signed_extend_retained {ell : ℕ} (X Y Z : Finset G) (param : Fin ell→G×G)
    (ω : Marking (PartnerVertex G) (Fin ell)) (m : ℕ)
    (hroom : ∀ i j, 84*ell*m < (signedPartnerPairs X Y Z (param i).1 (param i).2 j).card)
    (hret : ∀ i j, (retainedPairs ω i (signedPartnerPairs X Y Z (param i).1 (param i).2 j)).card ≤ m) :
    ∃ Q flex : (Fin ell×Fin 3) → Finset (PartnerVertex G×PartnerVertex G),
      (∀ ij, retainedPairs ω ij.1 (signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2) ⊆ flex ij ∧
        flex ij⊆Q ij ∧ Q ij⊆signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2 ∧
        (Q ij).card=7*m ∧ (flex ij).card=2*m) ∧ PairFamilyDisjoint Q := by
  classical
  let P (ij : Fin ell×Fin 3) := signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2
  let Q0 (ij : Fin ell×Fin 3) := retainedPairs ω ij.1 (P ij)
  have h1 (ij : Fin ell×Fin 3) : (↑(P ij) : Set (PartnerVertex G×PartnerVertex G)).InjOn Prod.fst := by
    intro a ha b hb h
    exact (signedPartnerPairs_inj (show a∈P ij from ha) (show b∈P ij from hb) (Or.inl h)).2
  have h2 (ij : Fin ell×Fin 3) : (↑(P ij) : Set (PartnerVertex G×PartnerVertex G)).InjOn Prod.snd := by
    intro a ha b hb h
    exact (signedPartnerPairs_inj (show a∈P ij from ha) (show b∈P ij from hb) (Or.inr h)).2
  have hb (ij : Fin ell×Fin 3) : 4*Fintype.card (Fin ell×Fin 3)*(7*m)<(P ij).card := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have he : 4*(ell*3)*(7*m)=84*ell*m := by ring
    rw [he]
    exact hroom ij.1 ij.2
  have hsub (ij : Fin ell×Fin 3) : Q0 ij⊆P ij := fun p hp => (mem_retainedPairs.mp hp).1
  have hcard (ij : Fin ell×Fin 3) : (Q0 ij).card≤7*m := (hret ij.1 ij.2).trans (by omega)
  obtain ⟨Q,hQ,hQd⟩ := extend_pair_families P Q0 (7*m) h1 h2 hb hsub hcard (signed_retained_disjoint X Y Z param ω)
  have hflex (ij : Fin ell×Fin 3) : ∃ T, Q0 ij⊆T ∧ T⊆Q ij ∧ T.card=2*m :=
    extend_flexible_pairs (Q0 ij) (Q ij) (2*m) (hQ ij).1 ((hret ij.1 ij.2).trans (by omega)) (by rw [(hQ ij).2.2]; omega)
  choose flex hflex using hflex
  refine ⟨Q,flex,?_ ,hQd⟩
  intro ij
  exact ⟨(hflex ij).1,(hflex ij).2.1,(hQ ij).2.1,(hQ ij).2.2,(hflex ij).2.2⟩

end DenseCyclicSums
