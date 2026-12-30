module
public import problems.dense_cyclic_sums.lean.ReserveLift

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {G C : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq C]

private theorem injOn_insert2 {A D : Type*} [DecidableEq A] (Q:Finset A) (a b:A) (π:A→D)
      (hq : ∀ f∈Q,∀ g∈Q,π f=π g→f=g)
      (hfa : ∀ f∈Q,π a≠π f) (hfb : ∀ f∈Q,π b≠π f)
      (hfab : π a≠π b) :
      ∀ f∈insert a (insert b Q),∀ g∈insert a (insert b Q),π f=π g→f=g := by
    intro f hf g hg H
    rcases Finset.mem_insert.mp hf with hF|hF
    · subst f
      rcases Finset.mem_insert.mp hg with hG|hG
      · exact hG.symm
      · rcases Finset.mem_insert.mp hG with hG|hG
        · subst g
          exact False.elim (hfab H)
        · exact False.elim (hfa g hG H)
    · rcases Finset.mem_insert.mp hF with hF|hF
      · subst f
        rcases Finset.mem_insert.mp hg with hG|hG
        · subst g
          exact False.elim (hfab H.symm)
        · rcases Finset.mem_insert.mp hG with hG|hG
          · exact hG.symm
          · exact False.elim (hfb g hG H)
      · rcases Finset.mem_insert.mp hg with hG|hG
        · subst g
          exact False.elim (hfa f hF H.symm)
        · rcases Finset.mem_insert.mp hG with hG|hG
          · subst g
            exact False.elim (hfb f hF H.symm)
          · exact hq f hF g hG H

/-- Elementary two-edge augmentation: erase a reserve edge (a,b) and
insert (x,b) and (a,y). Both new sums must be distinct and unoccupied. -/
theorem switch_step (I : DenseInstance G C) (M : Finset (Edge G C))
    (hM : M⊆I.edges) (hm : IsMatching M)
    (e : Edge G C) (he : e∈M) (x : C) (y : G)
    (hx : x∈I.X) (hy : y∈I.Y)
    (hxn : ∀ f∈M, f.1≠x) (hyn : ∀ f∈M,f.2.1≠y)
    (hz1 : I.label x+e.2.1∈I.Z) (hz2 : I.label e.1+y∈I.Z)
    (h12 : I.label e.1+y≠I.label x+e.2.1)
    (hz1n : ∀ f∈M,f.2.2≠I.label x+e.2.1)
    (hz2n : ∀ f∈M,f.2.2≠I.label e.1+y) :
    let a : Edge G C := (x,e.2.1,I.label x+e.2.1)
    let b : Edge G C := (e.1,y,I.label e.1+y)
    let N := insert a (insert b (M.erase e))
    N⊆I.edges ∧ IsMatching N ∧ N.card=M.card+1 := by
  dsimp only
  let a : Edge G C := (x,e.2.1,I.label x+e.2.1)
  let b : Edge G C := (e.1,y,I.label e.1+y)
  let Q := M.erase e
  have ha : a∈I.edges := (I.mem_edges _).2 ⟨hx,((I.mem_edges e).1 (hM he)).2.1,hz1,rfl⟩
  have hb : b∈I.edges := (I.mem_edges _).2 ⟨((I.mem_edges e).1 (hM he)).1,hy,hz2,rfl⟩
  have hax : ∀ f∈Q, a.1 ≠ f.1 := by
    intro f hf H
    exact hxn f (Finset.mem_erase.mp hf).2 H.symm
  have hbx : ∀ f∈Q, b.1 ≠ f.1 := by
    intro f hf H
    exact (Finset.mem_erase.mp hf).1 (hm.injX e he f (Finset.mem_erase.mp hf).2 H).symm
  have hay : ∀ f∈Q, a.2.1 ≠ f.2.1 := by
    intro f hf H
    exact (Finset.mem_erase.mp hf).1 (hm.injY e he f (Finset.mem_erase.mp hf).2 H).symm
  have hby : ∀ f∈Q, b.2.1 ≠ f.2.1 := by
    intro f hf H
    exact hyn f (Finset.mem_erase.mp hf).2 H.symm
  have haz : ∀ f∈Q, a.2.2 ≠ f.2.2 := by
    intro f hf H
    exact hz1n f (Finset.mem_erase.mp hf).2 H.symm
  have hbz : ∀ f∈Q, b.2.2 ≠ f.2.2 := by
    intro f hf H
    exact hz2n f (Finset.mem_erase.mp hf).2 H.symm
  have habx : a.1≠b.1 := (hxn e he).symm
  have haby : a.2.1≠b.2.1 := hyn e he
  have habz : a.2.2≠b.2.2 := h12.symm
  have hbN : b∉Q := fun h => hbx b h rfl
  have haN : a∉insert b Q := by
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact habx (congrArg Prod.fst h)
    · exact hax a h rfl
  change insert a (insert b Q)⊆I.edges ∧ IsMatching (insert a (insert b Q)) ∧
    (insert a (insert b Q)).card=M.card+1
  refine ⟨?_,?_,?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨ha,Finset.insert_subset_iff.mpr
      ⟨hb,(Finset.erase_subset _ _).trans hM⟩⟩
  · exact ⟨injOn_insert2 Q a b Prod.fst (fun f hf g hg => hm.injX f (Finset.mem_erase.mp hf).2 g (Finset.mem_erase.mp hg).2)
      hax hbx habx,
      injOn_insert2 Q a b (fun f=>f.2.1) (fun f hf g hg => hm.injY f (Finset.mem_erase.mp hf).2 g (Finset.mem_erase.mp hg).2)
      hay hby haby,
      injOn_insert2 Q a b (fun f=>f.2.2) (fun f hf g hg => hm.injZ f (Finset.mem_erase.mp hf).2 g (Finset.mem_erase.mp hg).2)
      haz hbz habz⟩
  · rw [Finset.card_insert_of_notMem haN,Finset.card_insert_of_notMem hbN]
    have hQ : Q.card+1=M.card := Finset.card_erase_add_one he
    omega

end DenseCyclicSums
