module

public import problems.ivan_jaffe_fork_isolate.lean.pack_defs
public import problems.ivan_jaffe_fork_isolate.lean.structure

/-! Redirecting collisions and counting new disjoint rows. -/

@[expose] public section


namespace VHat
open Finset
variable {α : Type*} [DecidableEq α]

namespace Pack

def reserve {L M H : Finset α} {F : Finset (Finset α)} (p : Pack F L M H) :
    Finset (Finset α) :=
  insert L (insert M (p.rows ∪ p.jumps))

private theorem reserve_count {L M H : Finset α} {F : Finset (Finset α)}
    (p : Pack F L M H) (hLM : L < M) :
    p.reserve.card = (H \ M).card + p.jumps.card + 2 := by
  have ds : Disjoint p.rows p.jumps := disjoint_left.mpr p.separate
  have hnM : M ∉ p.rows ∪ p.jumps := by
    intro hm
    rcases mem_union.mp hm with hm | hm
    · exact p.rows_outside M hm le_rfl
    · exact (p.jumps_bounds M hm).1.false
  have hnL : L ∉ insert M (p.rows ∪ p.jumps) := by
    intro hl
    rcases mem_insert.mp hl with e | hl
    · exact hLM.ne e
    · rcases mem_union.mp hl with hl | hl
      · exact p.rows_outside L hl hLM.le
      · exact (p.jumps_bounds L hl).1.not_ge hLM.le
  unfold reserve
  rw [card_insert_of_notMem hnL,card_insert_of_notMem hnM,card_union_of_disjoint ds,p.rows_card]

private theorem reserve_subset {L M H : Finset α} {F : Finset (Finset α)}
    (p : Pack F L M H) (hL : L ∈ F) (hM : M ∈ F) : p.reserve ⊆ F := by
  intro X hx
  simp only [reserve,mem_insert,mem_union] at hx
  rcases hx with rfl | rfl | hx | hx
  · exact hL
  · exact hM
  · exact p.rows_sub hx
  · exact p.jumps_sub hx

private theorem token_extra {L M H : Finset α} {F : Finset (Finset α)}
    (p : Pack F L M H) (sat : Sat L H F) (ns : ¬ Sep L H F) (dim : 2 ≤ (H \ L).card)
    :
    ∀ (k : ℕ) (S P : Finset α),
      Atom L F S → P ⊆ M \ L → P ⊆ S →
      (k = 0 ∧ S = M ∨ S ∈ p.rows ∧ ¬ M ≤ S ∧ p.level S = k) →
      ∃ T : Finset (Finset α), T ⊆ F ∧ Disjoint T p.reserve ∧
        P.card ≤ T.card + (p.jumps.card-k) := by
  classical
  have aux (n : ℕ) : ∀ (k : ℕ) (S P : Finset α),
      p.jumps.card-k = n →
      Atom L F S → P ⊆ M \ L → P ⊆ S →
      (k = 0 ∧ S = M ∨ S ∈ p.rows ∧ ¬ M ≤ S ∧ p.level S = k) →
      ∃ T : Finset (Finset α), T ⊆ F ∧ Disjoint T p.reserve ∧ P.card ≤ T.card+n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k S P hn atS hpM hpS state
      have ws (b : α) (hb : b ∈ P) : ∃ Q ∈ F, L < Q ∧ S.erase b ≤ Q ∧ b ∉ Q :=
        co_witness_pos sat ns dim atS (hpS hb) (mem_sdiff.mp (hpM hb)).2
      let g := fun b => if h : b ∈ P then (ws b h).choose else L
      have spec (b : α) (hb : b ∈ P) : g b ∈ F ∧ L < g b ∧ S.erase b ≤ g b ∧ b ∉ g b := by
        simpa [g,hb] using (ws b hb).choose_spec
      by_cases coll : ∃ b ∈ P, g b ∈ p.rows
      · obtain ⟨b,hb,hrow⟩ := coll
        obtain ⟨hQ,hLQ,hsub,hnQ⟩ := spec b hb
        have hbad : ¬ M ≤ g b := fun h => hnQ (h (mem_sdiff.mp (hpM hb)).1)
        have hAt := (p.exceptional (g b) hrow hbad).1
        obtain ⟨pos,ulim⟩ := p.levels _ hrow hbad
        have klt : k < p.level (g b) := by
          rcases state with ⟨rfl,_⟩ | ⟨prev,prevo,heq⟩
          · exact pos
          · have pl := p.exceptional S prev prevo
            have d : p.label S ≠ b := fun h => pl.2.2 (h ▸ (mem_sdiff.mp (hpM hb)).1)
            have chosen : p.label S ∈ g b := hsub (mem_erase.mpr ⟨d,pl.2.1⟩)
            rcases p.grows S prev prevo _ hrow hbad chosen with e | e
            · exact False.elim (hnQ (e ▸ hpS hb))
            · rwa [heq] at e
        have decrease : p.jumps.card-p.level (g b) < n := by omega
        have eraseM : P.erase b ⊆ M \ L := (erase_subset _ _).trans hpM
        have eraseS : P.erase b ⊆ g b := by
          intro y hy
          obtain ⟨ne,hy⟩ := mem_erase.mp hy
          exact hsub (mem_erase.mpr ⟨ne,hpS hy⟩)
        obtain ⟨T,ht,hd,hcount⟩ := ih _ decrease _ _ _ rfl hAt eraseM eraseS
          (Or.inr ⟨hrow,hbad,rfl⟩)
        have hcard := card_erase_of_mem hb
        have hP := card_pos.mpr (show P.Nonempty from ⟨b,hb⟩)
        exact ⟨T,ht,hd,by omega⟩
      · refine ⟨P.image g,?_,?_,?_⟩
        · intro X hx
          obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          exact (spec b hb).1
        · apply disjoint_left.mpr
          intro X hx hx'
          obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          obtain ⟨_,hLQ,_,hnQ⟩ := spec b hb
          have bM := (mem_sdiff.mp (hpM hb)).1
          simp only [reserve,mem_insert,mem_union] at hx'
          rcases hx' with e | e | hrow | hjump
          · exact hLQ.ne e.symm
          · exact hnQ (e.symm ▸ bM)
          · exact coll ⟨b,hb,hrow⟩
          · exact hnQ ((p.jumps_bounds _ hjump).1.le bM)
        · have inj : Set.InjOn g ↑P := by
            intro a ha b hb eq
            by_contra ne
            have hn := (spec a ha).2.2.2
            have hm := (spec b hb).2.2.1 (mem_erase.mpr ⟨ne,hpS ha⟩)
            exact hn (eq.symm ▸ hm)
          rw [card_image_of_injOn inj]
          omega
  intro k S P atS hpM hpS st
  exact aux _ k S P rfl atS hpM hpS st

theorem lower_bound {L M H : Finset α} {F : Finset (Finset α)}
    (p : Pack F L M H) (sat : Sat L H F) (ns : ¬ Sep L H F) (dim : 2 ≤ (H \ L).card)
    (atM : Atom L F M) (hL : L ∈ F) :
    (H \ L).card + 2 ≤ F.card := by
  have hLM := atM.2.1
  have hMH := (sat.bounds M atM.1).2
  obtain ⟨T,hT,hd,hcount⟩ := p.token_extra sat ns dim 0 M (M \ L) atM
    Subset.rfl sdiff_subset (Or.inl ⟨rfl,rfl⟩)
  have hc := p.reserve_count hLM
  have hwhole : (T ∪ p.reserve).card ≤ F.card :=
    card_le_card (union_subset hT (p.reserve_subset hL atM.1))
  rw [card_union_of_disjoint hd] at hwhole
  rw [card_sdiff_of_subset hLM.le] at hcount
  rw [card_sdiff_of_subset hMH] at hc
  rw [card_sdiff_of_subset (hLM.le.trans hMH)]
  have a := card_le_card hLM.le
  have b := card_le_card hMH
  omega

end Pack
end VHat
