module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Defs
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators

private theorem target_tuple_le {h n : ℕ} {a : Fin h → ℕ} (hs : ∑ i, a i = n) (i : Fin h) :
    a i ≤ n := by
  rw [← hs]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem target_tuple_rep {h n : ℕ} {X : Set ℕ} {a : Fin h → ℕ}
    (hi : Function.Injective a) (hm : ∀ i, a i ∈ X) (hs : ∑ i, a i = n) :
    Finset.univ.image a ∈ reps h X n := by
  classical
  simp only [reps, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp only [initialSegment,Finset.mem_filter,Finset.mem_range]
    exact ⟨by have := target_tuple_le hs i; omega,hm i⟩
  · simpa using Finset.card_image_of_injective Finset.univ hi
  · rw [Finset.sum_image hi.injOn]; exact hs

private theorem target_finset_rep {h n : ℕ} {A : Set ℕ} {r : Finset ℕ}
    (hc : r.card = h) (hs : ∑ x ∈ r, x = n) (hm : ∀ x ∈ r, x ∈ A) :
    Represents h A n := by
  let e : Fin h ≃ r := (finCongr hc.symm).trans r.equivFin.symm
  refine ⟨fun i => (e i).val, fun i => hm _ (e i).property, ?_⟩
  rw [Equiv.sum_comp e]
  change ∑ i ∈ r.attach, i.val = n
  exact (Finset.sum_attach r (fun x : ℕ => x)).trans hs

/-- The witness target encodes exactly the prescribed finite exchange. The hypotheses
are the local prefix membership and reservoir protection invariants, not a basis claim. -/
theorem generic_partition_target {h L B w : ℕ} {E X : Set ℕ} {A A' I J : Finset ℕ}
    (hh : 1≤h) (hLB : L≤B) (hw : h*B<w) (hA : ∀ x∈A, x≤L) (hI : I⊆A)
    (pkt : Packet h E X (Finset.range (L+1)) (I ∪ (((Finset.range (L+1)) \ A) \ J)) w B)
    (stable : ∀ x≤L, x∈A' ↔ x∈A)
    (newOnly : ∀ x>L, x∈A' → x∈X ∨ ∃ b, x∈pkt.block b)
    (deleted : ∀ x>B, x∈support h X w → x∉A')
    (planted : ∀ b x, x∈pkt.block b → x∈A')
    (F G : Finset ℕ) (hF : ∀ x∈F, x≤L) (hG : ∀ x∈G, x≤L) (hG' : Disjoint G A) :
    Represents h (((↑A' : Set ℕ) \ ↑F) ∪ ↑G) w ↔
      (∃ x∈I, x∉F) ∨ ∃ x∈G, x∉J := by
  classical
  constructor
  · rintro ⟨f,hm,hsum⟩
    have hc : ∀ j, f j∈X ∨ f j∈Finset.range (L+1) ∨ ∃ b, f j∈pkt.block b := by
      intro j
      rcases hm j with ⟨hj,_⟩|hj
      · by_cases hsmall : f j≤L
        · exact Or.inr (Or.inl (Finset.mem_range.mpr (by omega)))
        · rcases newOnly _ (by omega) hj with hx|hp
          · exact Or.inl hx
          · exact Or.inr (Or.inr hp)
      · exact Or.inr (Or.inl (Finset.mem_range.mpr (Nat.lt_succ_of_le (hG _ hj))))
    by_cases hnew : ∃ j b, f j∈pkt.block b
    · obtain ⟨b,j,hbj,_⟩ := pkt.exhaustive f hc hsum hnew
      have hb := b.property
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range] at hb
      have hble : b.val≤L := by
        rcases hb with hb|hb
        · exact hA _ (hI hb)
        · omega
      have hj := hm j
      rw [hbj] at hj
      rcases hj with ⟨hbA,hbF⟩|hg
      · have hbOld : b.val∈A := (stable _ hble).mp hbA
        rcases hb with hb|hb
        · exact Or.inl ⟨b.val,hb,hbF⟩
        · exact (hb.1.2 hbOld).elim
      · rcases hb with hb|hb
        · exact (Finset.disjoint_left.mp hG' hg (hI hb)).elim
        · exact Or.inr ⟨b.val,hg,hb.2⟩
    · have hnot : ∀ j, f j∈X ∨ f j∈Finset.range (L+1) := by
        intro j
        rcases hc j with hx|hv|⟨b,hb⟩
        · exact Or.inl hx
        · exact Or.inr hv
        · exact (hnew ⟨j,b,hb⟩).elim
      obtain ⟨hinj,hX⟩ := pkt.old_only f hnot hsum
      have hhuge : ∃ j, B<f j := by
        by_contra! hsmall
        have hle : ∑ j, f j ≤ h*B := by
          calc
            ∑ j, f j ≤ ∑ _j : Fin h, B := Finset.sum_le_sum (fun j _ => hsmall j)
            _ = h*B := by simp
        omega
      obtain ⟨j,hj⟩ := hhuge
      have hrep := target_tuple_rep hinj hX hsum
      have hsup : f j∈support h X w := Finset.mem_biUnion.mpr
        ⟨_,hrep,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
      rcases hm j with ⟨hjA,_⟩|hjG
      · exact (deleted _ hj hsup hjA).elim
      · have := hG _ hjG; omega
  · intro H
    have hlab : ∃ b : ↥(I ∪ (((Finset.range (L+1)) \ A) \ J)),
        b.val∈(((↑A' : Set ℕ) \ ↑F) ∪ ↑G) := by
      rcases H with ⟨x,hx,hxF⟩|⟨x,hx,hxJ⟩
      · exact ⟨⟨x,Finset.mem_union_left _ hx⟩,Or.inl ⟨(stable _ (hA _ (hI hx))).mpr (hI hx),hxF⟩⟩
      · have hxA : x∉A := fun hp => Finset.disjoint_left.mp hG' hx hp
        exact ⟨⟨x,Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hG _ hx)),hxA⟩,hxJ⟩)⟩,Or.inr hx⟩
    obtain ⟨b,hb⟩ := hlab
    have hbL : b.val≤L := by
      have H := b.property
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_range] at H
      rcases H with H|H
      · exact hA _ (hI H)
      · omega
    have hbnot : b.val∉pkt.block b := by
      intro hb'
      have := (pkt.fresh b _ hb').2.2.2
      omega
    apply target_finset_rep (r:=insert b.val (pkt.block b))
    · rw [Finset.card_insert_of_notMem hbnot,pkt.card_block]
      omega
    · rw [Finset.sum_insert hbnot,add_comm,pkt.sum_block]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hb
      · refine Or.inl ⟨planted b x hx,?_⟩
        intro hxF
        have := (pkt.fresh b _ hx).2.2.2
        have := hF _ hxF
        omega

end SquarefreeOscillation
