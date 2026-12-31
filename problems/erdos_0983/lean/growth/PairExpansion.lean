module
public import problems.erdos_0983.lean.growth.PairGraph
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset

/-- A collection of disjoint original pairs covers twice as many integers as pairs.
Each pair uses a common anchor p and two extra cofactor labels g,h. -/
theorem witness_of_pair_items {A W : Finset ℕ} {C B : Finset (ℕ×ℕ)}
    {p g h : ℕ×ℕ→ℕ} {n r : ℕ}
    (hA : A⊆Icc 1 n)
    (hCA : ∀ e∈C,e.1∈A ∧ e.2∈A)
    (hfst : Set.InjOn Prod.fst (C : Set (ℕ×ℕ)))
    (hsnd : Set.InjOn Prod.snd (C : Set (ℕ×ℕ)))
    (hdis : Disjoint (C.image Prod.fst) (C.image Prod.snd))
    (hsupp : ∀ e∈C,∀ a∈({e.1,e.2}:Finset ℕ),
      a.primeFactors⊆W∪{p e,g e,h e})
    (hB : B⊆C) (hBc : r<2*B.card)
    (hbudget : (W∪B.image g∪B.image h).card+B.card≤r)
    (hrn : r≤n.primeCounting) : Witness A r := by
  let D := pairUsed B
  have hDA : D⊆A := by
    intro a ha
    rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact (hCA e (hB he)).1
    · exact (hCA e (hB he)).2
  have hDc : D.card=2*B.card :=
    pairUsed_card B (hfst.mono hB) (hsnd.mono hB)
      (hdis.mono (image_mono Prod.fst hB) (image_mono Prod.snd hB))
  let U := W∪B.image g∪B.image h∪B.image p
  have hUc : U.card≤r := by
    unfold U
    exact (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans hbudget)
  apply witness_of_small_cover hA hDA (hDc.symm ▸ hBc) hUc hrn
  intro a ha z hz
  obtain ⟨e,he,hae⟩ : ∃ e∈B,a∈({e.1,e.2}:Finset ℕ) := by
    rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact ⟨e,he,by simp⟩
    · exact ⟨e,he,by simp⟩
  rcases mem_union.mp (hsupp e (hB he) a hae hz) with H|H
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ H))
  · rcases mem_insert.mp H with rfl|H
    · exact mem_union_right _ (mem_image_of_mem _ he)
    · rcases mem_insert.mp H with rfl|H
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he)))
      · rw [mem_singleton] at H
        subst z
        exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he))

/-- Enlarging the allowed sampled set by two fresh labels reserves two slots in
 the cofactor support budget. The labels are removed before expanding originals. -/
theorem nested_pair_graph_witness {A W Q : Finset ℕ} {C : Finset (ℕ×ℕ)}
    {p g h : ℕ×ℕ→ℕ} {n d l y R : ℕ}
    (hA : A⊆Icc 1 n)
    (hCA : ∀ e∈C,e.1∈A ∧ e.2∈A)
    (hfst : Set.InjOn Prod.fst (C : Set (ℕ×ℕ)))
    (hsnd : Set.InjOn Prod.snd (C : Set (ℕ×ℕ)))
    (hdis : Disjoint (C.image Prod.fst) (C.image Prod.snd))
    (hsupp : ∀ e∈C,∀ a∈({e.1,e.2}:Finset ℕ),
      a.primeFactors⊆W∪{p e,g e,h e})
    (hQ : ∀ e∈C,h e∈Q)
    (hpaths : 2*Q.card<(d/2)^l)
    (hE : 2*(2*d*Q.card+R+(4*l+2))+(C.image g).card<C.card)
    (hpay : 8*(4*l+2)*y≤R) (hy : 4*l+2≤y)
    (hWcap : W.card+2≤2*y-1)
    (hWn : ∀ a∈W,a≤n) (hgn : ∀ e∈C,g e≤n) (hhn : ∀ e∈C,h e≤n)
    (hrn : 4*R≤n.primeCounting) : Witness A (4*R) := by
  let Waug := W∪{n+1,n+2}
  have hWaug : Waug.card≤2*y-1 := by
    have H := card_union_le W ({n+1,n+2}:Finset ℕ)
    have J : ({n+1,n+2}:Finset ℕ).card=2 := by simp
    unfold Waug
    omega
  obtain ⟨B,hB,hBc,hWabc⟩ := paired_multigraph_extract C g h Waug (C.image g) Q
    (fun e he=>mem_image_of_mem _ he) hQ hpaths hE hpay hy hWaug
  let U := W∪B.image g∪B.image h
  have hUn : ∀ a∈U,a≤n := by
    intro a ha
    rcases mem_union.mp ha with H|H
    · rcases mem_union.mp H with H|H
      · exact hWn a H
      · obtain ⟨e,he,rfl⟩ := mem_image.mp H
        exact hgn e (hB he)
    · obtain ⟨e,he,rfl⟩ := mem_image.mp H
      exact hhn e (hB he)
  have hUdis : Disjoint U ({n+1,n+2}:Finset ℕ) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    have H := hUn a ha
    rcases mem_insert.mp hb with rfl|hb
    · omega
    · rw [mem_singleton] at hb
      omega
  have hUeq : U∪{n+1,n+2}=Waug∪B.image g∪B.image h := by
    simp only [U,Waug]; ac_rfl
  have hUc : U.card+2≤2*R := by
    rw [←hUeq,card_union_of_disjoint hUdis] at hWabc
    have J : ({n+1,n+2}:Finset ℕ).card=2 := by simp
    omega
  exact witness_of_pair_items hA hCA hfst hsnd hdis hsupp hB (by omega)
    (by change U.card+B.card≤4*R; omega) hrn

#print axioms witness_of_pair_items
#print axioms nested_pair_graph_witness

end Erdos983Intermediate.Growth
