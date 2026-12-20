module

public import problems.oneill_spiro_diagonal.lean.d2_construction
public import Mathlib.Data.Finset.Sort

/-! Counting the blow-up construction and transporting it to the polygon on 30m vertices. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
variable {m : ℕ} [NeZero m]

theorem d2Family_card_bound (m : ℕ) [NeZero m] :
    (d2Family m).card ≤ 130*m^2 + 30*m.choose 2 := by
  classical
  let UV : Finset (Fin m) := univ
  let P := (UV.product UV).filter (fun t => t.1 < t.2)
  let L := baseWords.product (UV.product UV)
  let R := (univ : Finset D2Base).product P
  let ltr : (D2Base × D2Base × D2Base) × (Fin m × Fin m) → Finset (BlV m) :=
    fun t => {loc t.1.1 t.2.1, loc t.1.2.1 t.2.2, loc t.1.2.2 (-(t.2.1+t.2.2))}
  let rtr : D2Base × (Fin m × Fin m) → Finset (BlV m) :=
    fun t => {loc t.1 t.2.1, loc t.1 t.2.2, loc (helper t.1) (t.2.1+t.2.2)}
  have lat {a b c : BlV m} (h : Latin a b c) (ab : blk a < blk b) (bc : blk b < blk c) :
      ({a,b,c} : Finset (BlV m)) ∈ L.image ltr := by
    refine mem_image.mpr ⟨((blk a,blk b,blk c),(res a,res b)), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ab,bc,h.1⟩,
        mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
    · have eq : -(res a + res b) = res c := by
        apply add_left_cancel (a := res a + res b)
        exact (add_neg_cancel _).trans h.2.symm
      change {loc (blk a) (res a),loc (blk b) (res b),loc (blk c) (-(res a+res b))} = {a,b,c}
      rw [eq]
      rfl
  have rep {a b c : BlV m} (h : Repair a b c) :
      ({a,b,c} : Finset (BlV m)) ∈ R.image rtr := by
    refine mem_image.mpr ⟨(blk a,(res a,res b)), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h.2.1⟩⟩
    · have eb : b = loc (blk a) (res b) := bl_ext h.1.symm rfl
      have ec : c = loc (helper (blk a)) (res a + res b) := bl_ext h.2.2.1 h.2.2.2
      change {loc (blk a) (res a),loc (blk a) (res b),loc (helper (blk a)) (res a+res b)} = {a,b,c}
      rw [←eb,←ec]
      rfl
  have latin_rot {a b c : BlV m} (h : Latin a b c) : Latin b c a :=
    ⟨basePos_rotate _ _ _ h.1, by have hr := h.2; grind [add_comm,add_assoc]⟩
  have sub : d2Family m ⊆ L.image ltr ∪ R.image rtr := by
    intro T ht
    obtain ⟨a,b,c,h,rfl⟩ := (mem_filter.mp ht).2
    rw [mem_union]
    rcases h with lh|rh|rh|rh
    · left
      have pos := lh.1.1
      unfold CCW at pos
      rcases pos with ⟨ab,bc⟩|⟨bc,ca⟩|⟨ca,ab⟩
      · exact lat lh ab bc
      · rw [rotate_tri a b c]
        exact lat (latin_rot lh) bc ca
      · rw [rotate_tri a b c,rotate_tri b c a]
        exact lat (latin_rot (latin_rot lh)) ca ab
    · exact Or.inr (rep rh)
    · rw [rotate_tri a b c]
      exact Or.inr (rep rh)
    · rw [rotate_tri a b c,rotate_tri b c a]
      exact Or.inr (rep rh)
  have pcard : P.card = m.choose 2 := by
    simpa [P,UV] using (Finset.card_product_filter_lt (s := (univ : Finset (Fin m))))
  calc
    (d2Family m).card ≤ (L.image ltr ∪ R.image rtr).card := card_le_card sub
    _ ≤ (L.image ltr).card + (R.image rtr).card := card_union_le _ _
    _ ≤ L.card + R.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [L,R,UV,baseWords_count,pcard,pow_two]

private theorem ccw_oi {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (a b c : α) : CCW (e a) (e b) (e c) ↔ CCW a b c := by
  simp [CCW]

private theorem sat_oi {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (H : Finset (Finset α)) (hs : D2Saturated H) :
    D2Saturated (H.map ((Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding)) := by
  classical
  let f := e.toEquiv.toEmbedding
  let g := (Finset.mapEmbedding f).toEmbedding
  change D2Saturated (H.map g)
  have triple (a b c : α) : g {a,b,c} = {e a,e b,e c} := by
    change ({a,b,c} : Finset α).map f = _
    simp [f]
  have transfer (J : Finset (Finset α)) (a b c : α) :
      HasTri (J.map g) (e a) (e b) (e c) ↔ HasTri J a b c := by
    unfold HasTri
    rw [←triple a b c]
    exact mem_map' g
  have push (J : Finset (Finset α)) (s : SameConflict J) : SameConflict (J.map g) := by
    obtain ⟨a,b,c,d,ne,ca,cb,ta,tb⟩ := s
    exact ⟨e a,e b,e c,e d,fun eq => ne (e.injective eq),(ccw_oi e _ _ _).mpr ca,
      (ccw_oi e _ _ _).mpr cb,(transfer J _ _ _).mpr ta,(transfer J _ _ _).mpr tb⟩
  have pull (J : Finset (Finset α)) (s : SameConflict (J.map g)) : SameConflict J := by
    obtain ⟨a,b,c,d,ne,ca,cb,ta,tb⟩ := s
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    obtain ⟨c,rfl⟩ := e.surjective c
    obtain ⟨d,rfl⟩ := e.surjective d
    exact ⟨a,b,c,d,fun eq => ne (congrArg e eq),(ccw_oi e _ _ _).mp ca,
      (ccw_oi e _ _ _).mp cb,(transfer J _ _ _).mp ta,(transfer J _ _ _).mp tb⟩
  refine ⟨?_, fun con => hs.2.1 (pull H con), ?_⟩
  · intro T ht
    obtain ⟨U,hu,rfl⟩ := mem_map.mp ht
    change (U.map f).card = 3
    rw [card_map]
    exact hs.1 _ hu
  · intro a b c hc hm
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    obtain ⟨c,rfl⟩ := e.surjective c
    have old := hs.2.2 a b c ((ccw_oi e _ _ _).mp hc)
      (fun jt => hm ((transfer H _ _ _).mpr jt))
    have moved := push _ old
    rwa [map_insert,triple a b c] at moved

theorem oneill_spiro_D2_subsequence (m : ℕ) (hm : 0 < m) :
    ∃ H : Finset (Finset (Fin (30*m))),
      D2Saturated H ∧ 180*H.card ≤ 29*(30*m)^2 := by
  classical
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let e : BlV m ≃o Fin (30*m) := (Fintype.orderIsoFinOfCardEq (BlV m)
    (show Fintype.card (BlV m) = 30*m from by
      change Fintype.card (Fin 30 × Fin m) = 30*m
      simp)).symm
  let H := (d2Family m).map ((Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding)
  refine ⟨H,sat_oi e _ (d2Family_sat m),?_⟩
  have hc : H.card = (d2Family m).card := by simp [H]
  have hp := d2Family_card_bound m
  have hb : m * (m-1) ≤ m*m := Nat.mul_le_mul_left m (Nat.sub_le _ _)
  have hchoose : m.choose 2 * 2 ≤ m * (m-1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_le_self _ _
  rw [hc]
  nlinarith only [hp,hb,hchoose]

theorem oneill_spiro_D2_arbitrarily_large (N : ℕ) :
    ∃ n ≥ N, ∃ H : Finset (Finset (Fin n)),
      D2Saturated H ∧ 180*H.card ≤ 29*n^2 := by
  have hp : 0 < N+1 := by omega
  obtain ⟨H,hs,hb⟩ := oneill_spiro_D2_subsequence (N+1) hp
  exact ⟨30*(N+1),by omega,H,hs,hb⟩

end ConvexDiagonal
