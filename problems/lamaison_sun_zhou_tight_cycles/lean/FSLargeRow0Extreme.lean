module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeExtremeBase
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset

theorem fsLarge_extreme_rows (P : FSLargePlan) {K N : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N)
    (x : Fin (P.d*N)) (g : ℕ) (hg : g=3 ∨ g=4)
    (hG : fsLGroup (P.orderData K N) P.d x.val=g) :
    P.extreme N g (fsLLocal (P.orderData K N) P.d K N x.val) ↔
      x.val/P.d=0 ∨
      (x.val/P.d=N-K ∧ (if g=4 then P.activeIndex (x.val%P.d)-P.t else P.activeIndex (x.val%P.d))<P.t/2) := by
  have E := fsLarge_extreme_iff (K:=K) (N:=N) (v:=x.val) P ht (by omega)
    (by simpa [hG] using hg)
  rw [hG] at E
  have hd : 0<P.d := by have H := fsLarge_d_ge P ht; omega
  have hq : x.val/P.d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by exact x.isLt.trans_le (Nat.le_of_eq (Nat.mul_comm _ _)))
  have hlev : fsLLevel (P.orderData K N) P.d K N x.val=fsLevel K N 0 (x.val/P.d) := by
    unfold fsLLevel
    rw [hG]
    change fsLevel K N (P.phase K N g) (x.val/P.d)=_
    unfold FSLargePlan.phase
    rw [ite_eq_left (show g<7 by omega)]
  rw [hlev] at E
  have h1 := fsLevel_at_wrap (K:=K) (phase:=0) (by omega) hc (by omega) hq
  have h2 : fsLevel K N 0 (x.val/P.d)=N-2 ↔ x.val/P.d=N-K := by
    rw [←fsLevel_penultimate hK hKN hc]
    exact ⟨fsLevel_inj (by omega) hc hq (by omega),fun h=>congrArg (fsLevel K N 0) h⟩
  rw [h1,h2] at E
  exact E

theorem fsLarge_piece_select_extreme (P : FSLargePlan) (N G l g : ℕ)
    (hg : g=3 ∨ g=4) :
    P.piece N G l=(if g=3 then 11 else 0) ↔ G=g ∧ P.extreme N G l := by
  rcases hg with rfl|rfl
  · by_cases h : G=3
    · subst G
      by_cases hE : P.extreme N 3 l <;> cases hR : P.reversed <;> simp [FSLargePlan.piece,hE,hR]
    · simp only [h,false_and,ite_true]
      unfold FSLargePlan.piece
      split_ifs <;> simp_all
  · by_cases h : G=4
    · subst G
      by_cases hE : P.extreme N 4 l <;> cases hR : P.reversed <;> simp [FSLargePlan.piece,hE,hR]
    · simp only [h,false_and,show (4:ℕ)≠3 by decide,ite_false]
      unfold FSLargePlan.piece
      split_ifs <;> simp_all

theorem fsLarge_piece_extreme_iff (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N)
    (x : Fin (P.d*N)) (g : ℕ) (hg : g=3 ∨ g=4) :
    fsLPiece (P.orderData K N) P.d K N x.val=(if g=3 then 11 else 0) ↔
      fsLGroup (P.orderData K N) P.d x.val=g ∧
        (x.val/P.d=0 ∨ (x.val/P.d=N-K ∧
          (if g=4 then P.activeIndex (x.val%P.d)-P.t else P.activeIndex (x.val%P.d))<P.t/2)) := by
  unfold fsLPiece
  change P.piece N _ _=_ ↔ _
  rw [fsLarge_piece_select_extreme P N _ _ g hg]
  constructor
  · rintro ⟨hG,hE⟩
    refine ⟨hG,?_⟩
    rw [hG] at hE
    exact (fsLarge_extreme_rows P ht hK hKN hc x g hg hG).mp hE
  · rintro ⟨hG,hE⟩
    refine ⟨hG,?_⟩
    rw [hG]
    exact (fsLarge_extreme_rows P ht hK hKN hc x g hg hG).mpr hE

theorem fsActiveClasses_half_iff (P : FSLargePlan) {lo c : ℕ}
    (hm : c∈fsActiveClasses P lo P.t) :
    P.activeIndex c-lo<P.t/2 ↔ c∈fsActiveClasses P lo (P.t/2) := by
  obtain ⟨a,ha,ha',rfl⟩ := fsActiveClasses_mem.mp hm
  rw [fsLarge_active_index]
  constructor
  · intro h
    exact fsActiveClasses_mem.mpr ⟨a,ha,by omega,rfl⟩
  · intro h
    obtain ⟨a',ha1,ha2,he⟩ := fsActiveClasses_mem.mp h
    have H := fsLarge_activeClass_inj P he
    omega

theorem fsLarge_extreme_group_set (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N)
    (i : Fin (P.d*N)) (g : ℕ) (hg : g=3 ∨ g=4) :
    let lo := if g=3 then 0 else P.t
    (edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=(if g=3 then 11 else 0)) =
      fsRowSet P.d K N i 0 (fsActiveClasses P lo P.t) ∪
      fsRowSet P.d K N i (N-K) (fsActiveClasses P lo (P.t/2)) := by
  let lo := if g=3 then 0 else P.t
  have hd : 0<P.d := by have H := fsLarge_d_ge P ht; omega
  have hlo : lo+P.t≤2*P.t+2 := by dsimp [lo]; split_ifs <;> omega
  ext x
  have hC : fsLGroup (P.orderData K N) P.d x.val=g ↔ x.val%P.d∈fsActiveClasses P lo P.t := by
    have H := Nat.mod_lt x.val hd
    change P.group (x.val%P.d)=g ↔ _
    rcases hg with rfl|rfl
    · rw [fsLarge_group_H_idx_iff P H,fsActiveClasses_mem]
      simp only [lo,ite_true,zero_add,zero_le,true_and]
      constructor
      · rintro ⟨a,ha,he⟩; exact ⟨a,ha,he.symm⟩
      · rintro ⟨a,ha,he⟩; exact ⟨a,ha,he.symm⟩
    · rw [fsLarge_group_B_idx_iff P H,fsActiveClasses_mem]
      simp only [lo,show (4:ℕ)≠3 by decide,ite_false]
      constructor
      · rintro ⟨a,h1,h2,he⟩; exact ⟨a,h1,by omega,he.symm⟩
      · rintro ⟨a,h1,h2,he⟩; exact ⟨a,h1,by omega,he.symm⟩
  have hSub : fsActiveClasses P lo (P.t/2)⊆fsActiveClasses P lo P.t := by
    intro c h
    obtain ⟨a,h1,h2,he⟩ := fsActiveClasses_mem.mp h
    exact fsActiveClasses_mem.mpr ⟨a,h1,by omega,he⟩
  have Hhalf : ∀ hm : x.val%P.d∈fsActiveClasses P lo P.t,
      (if g=4 then P.activeIndex (x.val%P.d)-P.t else P.activeIndex (x.val%P.d))<P.t/2 ↔
      x.val%P.d∈fsActiveClasses P lo (P.t/2) := by
    intro hm
    have H := fsActiveClasses_half_iff P hm
    rcases hg with rfl|rfl <;> simpa [lo] using H
  simp only [mem_filter,fsRowSet,mem_union,fsLarge_piece_extreme_iff P ht hK hKN hc x g hg,hC]
  constructor
  · rintro ⟨he,hg',hq|⟨hq,hhalf⟩⟩
    · exact Or.inl ⟨he,hq,hg'⟩
    · exact Or.inr ⟨he,hq,(Hhalf hg').mp hhalf⟩
  · rintro (⟨he,hq,hg'⟩|⟨he,hq,hg'⟩)
    · exact ⟨he,hg',Or.inl hq⟩
    · exact ⟨he,hSub hg',Or.inr ⟨hq,(Hhalf (hSub hg')).mpr hg'⟩⟩

theorem fsLarge_extreme_row0_count (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (i : Fin (P.d*N)) (hi : i.val<P.d) (g : ℕ) (hg : g=3 ∨ g=4) :
    let lo := if g=3 then 0 else P.t
    ((edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=(if g=3 then 11 else 0))).card =
      P.t/2+((fsActiveClasses P lo P.t).filter (fun c=>i.val≤c)).card := by
  let lo := if g=3 then 0 else P.t
  have hd : 0<P.d := by have H := fsLarge_d_ge P ht; omega
  have hlo : lo+P.t≤2*P.t+2 := by dsimp [lo]; split_ifs <;> omega
  have hlo' : lo+P.t/2≤2*P.t+2 := by omega
  have H := fsLarge_extreme_group_set P ht hK hKN hc i g hg
  rw [H,Finset.card_union_of_disjoint]
  · have H0 := fsRowSet_card hd (by omega : 0<N) hKN.le (by omega : 0<N) i
        (fsActiveClasses P lo P.t) (fun _=>fsActiveClasses_bound hlo)
    have HR := fsRowSet_card hd (by omega : 0<N) hKN.le (by omega : N-K<N) i
        (fsActiveClasses P lo (P.t/2)) (fun _=>fsActiveClasses_bound hlo')
    rw [H0,HR]
    simp only [Nat.mul_zero,zero_add]
    have H0' : (fsActiveClasses P lo P.t).filter (fun c=>fsInWindow (P.d*N) (P.d*K) i.val c) =
        (fsActiveClasses P lo P.t).filter (fun c=>i.val≤c) := by
      ext c
      simp only [mem_filter]
      by_cases h : c∈fsActiveClasses P lo P.t
      · rw [fsWindow_row00 hK hKN hi (fsActiveClasses_bound hlo h)]
      · simp [h]
    have HR' : (fsActiveClasses P lo (P.t/2)).filter
        (fun c=>fsInWindow (P.d*N) (P.d*K) i.val (P.d*(N-K)+c)) =
        fsActiveClasses P lo (P.t/2) :=
      filter_true_of_mem (fun c h => fsWindow_row0R hK hKN hNK hi (fsActiveClasses_bound hlo' h))
    rw [H0',HR',fsActiveClasses_card,Nat.add_comm]
  · apply disjoint_left.mpr
    intro x h0 hR
    obtain ⟨_,hq0,_⟩ := mem_filter.mp h0
    obtain ⟨_,hqR,_⟩ := mem_filter.mp hR
    omega

theorem fsLarge_extreme_row0_before (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (i : Fin (P.d*N)) (hi : i.val<P.d) (g : ℕ) (hg : g=3 ∨ g=4)
    (hbefore : i.val≤P.activeClass (if g=3 then 0 else P.t)) :
    ((edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=(if g=3 then 11 else 0))).card =
      3*P.t/2 := by
  rw [fsLarge_extreme_row0_count P ht hK hKN hNK hc i hi g hg]
  have HE : (fsActiveClasses P (if g=3 then 0 else P.t) P.t).filter (fun c=>i.val≤c)=
      fsActiveClasses P (if g=3 then 0 else P.t) P.t := by
    apply filter_true_of_mem
    intro c hc'
    obtain ⟨a,ha,_,rfl⟩ := fsActiveClasses_mem.mp hc'
    have H : P.activeClass (if g=3 then 0 else P.t)≤P.activeClass a := by
      by_contra! h
      have H := (fsLarge_activeClass_lt_iff P a _).mp h
      omega
    exact hbefore.trans H
  rw [HE,fsActiveClasses_card]
  omega

theorem fsLarge_extreme_row0_after (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (i : Fin (P.d*N)) (hi : i.val<P.d) (g : ℕ) (hg : g=3 ∨ g=4)
    (hafter : P.activeClass ((if g=3 then 0 else P.t)+P.t-1) < i.val) :
    ((edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=(if g=3 then 11 else 0))).card =
      P.t/2 := by
  rw [fsLarge_extreme_row0_count P ht hK hKN hNK hc i hi g hg]
  have HE : (fsActiveClasses P (if g=3 then 0 else P.t) P.t).filter (fun c=>i.val≤c)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro c h
    obtain ⟨hm,hc'⟩ := mem_filter.mp h
    obtain ⟨a,_,ha,rfl⟩ := fsActiveClasses_mem.mp hm
    have H : P.activeClass a≤P.activeClass ((if g=3 then 0 else P.t)+P.t-1) := by
      by_contra! h
      have H := (fsLarge_activeClass_lt_iff P _ a).mp h
      omega
    omega
  rw [HE,card_empty,Nat.add_zero]

end LSZTightCycles.GeneralCycle
