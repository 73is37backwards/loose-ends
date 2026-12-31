module
public import problems.dense_cyclic_sums.lean.ReserveSwitchStep
public import problems.dense_cyclic_sums.lean.ReserveSwitchChoice
public import problems.dense_cyclic_sums.lean.MatchingOperations

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {G C : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq C]

set_option maxHeartbeats 1500000

/-- Each remaining unmatched pair can consume a distinct reserve edge and
at most two more output-pool elements. A quota of 5 per initial unmatched
pair suffices for all steps. -/
theorem augment_from_reserve (I : DenseInstance G C)
    (hbalanced : I.X.card=I.Y.card)
    (P : Finset G) (hP : P⊆I.Z)
    (M R : Finset (Edge G C)) (hM : M⊆I.edges) (hm : IsMatching M)
    (hR : R⊆M)
    (hl : ∀ a∈R,∀ b∈R,I.label a.1=I.label b.1→a=b)
    (hout : ∀ e∈M,e.2.2∉P)
    (hquota : ∀ x y, 5*(I.X.card-M.card) ≤ (goodReserveEdges I P R x y).card) :
    ∃ N : Finset (Edge G C), N⊆I.edges ∧ IsMatching N ∧ N.card=I.X.card := by
  let L := I.X.card-M.card
  have hcard : M.card≤I.X.card := by
    rw [←hm.card_coveredX]
    exact Finset.card_le_card (coveredX_subset hM)
  have hiter : ∀ j : ℕ, j≤L →
      ∃ (N : Finset (Edge G C)) (U : Finset (Edge G C)) (F : Finset G),
        N⊆I.edges ∧ IsMatching N ∧ N.card=M.card+j ∧
        U.card=j ∧ F.card≤2*j ∧ R\U⊆N ∧
        (∀ e∈N,e.2.2∈P→e.2.2∈F) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨M,∅,∅,hM,hm,by simp,by simp,by simp,by simpa using hR,?_⟩
      intro e he hp
      exact False.elim (hout e he hp)
    | succ j ih =>
      intro hj
      have hj' : j≤L := by omega
      obtain ⟨N,U,F,hN,hn,hNcard,hUcard,hFcard,hremain,hoccupied⟩ := ih hj'
      have hNlt : N.card<I.X.card := by dsimp [L] at hj; omega
      have hxCard : (coveredX N).card<I.X.card := by simpa [hn.card_coveredX] using hNlt
      have hyCard : (coveredY N).card<I.Y.card := by simpa [hn.card_coveredY,←hbalanced] using hNlt
      obtain ⟨x,hx,hxn⟩ := Finset.exists_mem_notMem_of_card_lt_card hxCard
      obtain ⟨y,hy,hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card hyCard
      have hxn' : ∀ f∈N,f.1≠x := by
        intro f hf H
        exact hxn (Finset.mem_image.mpr ⟨f,hf,H⟩)
      have hyn' : ∀ f∈N,f.2.1≠y := by
        intro f hf H
        exact hyn (Finset.mem_image.mpr ⟨f,hf,H⟩)
      have hgood : U.card+2*F.card < (goodReserveEdges I P R (I.label x) y).card := by
        have h := hquota (I.label x) y
        change 5*L≤_ at h
        omega
      obtain ⟨e,he,heU,hf2,hf1⟩ := exists_good_switch I P R U F (I.label x) y
        (hm.mono hR) hl hgood
      have heR : e∈R := (Finset.mem_filter.mp he).1
      have heN : e∈N := hremain (Finset.mem_sdiff.mpr ⟨heR,heU⟩)
      obtain ⟨hz2,hz1,h12⟩ := (Finset.mem_filter.mp he).2
      have hz1n : ∀ f∈N,f.2.2≠I.label x+e.2.1 := by
        intro f hf H
        exact hf1 (H ▸ hoccupied f hf (H.symm ▸ hz1))
      have hz2n : ∀ f∈N,f.2.2≠I.label e.1+y := by
        intro f hf H
        exact hf2 (H ▸ hoccupied f hf (H.symm ▸ hz2))
      let a : Edge G C := (x,e.2.1,I.label x+e.2.1)
      let b : Edge G C := (e.1,y,I.label e.1+y)
      let Q := insert a (insert b (N.erase e))
      have hstep := switch_step I N hN hn e heN x y hx hy hxn' hyn'
        (hP hz1) (hP hz2) h12 hz1n hz2n
      change Q⊆I.edges ∧ IsMatching Q ∧ Q.card=N.card+1 at hstep
      refine ⟨Q,insert e U,insert a.2.2 (insert b.2.2 F),
        hstep.1,hstep.2.1,by omega,?_,?_,?_,?_⟩
      · rw [Finset.card_insert_of_notMem heU,hUcard]
      · have h1 := Finset.card_insert_le (a:=a.2.2) (s:=insert b.2.2 F)
        have h2 := Finset.card_insert_le (a:=b.2.2) (s:=F)
        omega
      · intro f hf
        obtain ⟨hfR,hfU⟩ := Finset.mem_sdiff.mp hf
        have hfU' : f∉U := fun h => hfU (Finset.mem_insert_of_mem h)
        have hfe : f≠e := fun H => hfU (Finset.mem_insert.mpr (Or.inl H))
        have hfN := hremain (Finset.mem_sdiff.mpr ⟨hfR,hfU'⟩)
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_erase.mpr ⟨hfe,hfN⟩
      · intro f hf hp
        rcases Finset.mem_insert.mp hf with hA|hA
        · rw [hA]
          exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hA with hB|hB
          · rw [hB]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (hoccupied f (Finset.mem_erase.mp hB).2 hp))
  obtain ⟨N,U,F,hN,hn,hNcard,_,_,_,_⟩ := hiter L (le_refl _)
  exact ⟨N,hN,hn,by dsimp [L] at hNcard; omega⟩

end DenseCyclicSums
