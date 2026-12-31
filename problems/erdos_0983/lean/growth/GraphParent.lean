module
public import problems.erdos_0983.lean.growth.GraphGrowth
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

variable {α β : Type*} [DecidableEq β]

noncomputable def depth (C : Finset α) (g h : α → β) (v w : β) : ℕ := by
  classical
  exact if h : ∃ i,w ∈ ball C g h v i then Nat.find h else 0

theorem depth_le {C : Finset α} {g h : α → β} {v w : β} {i : ℕ}
    (hw : w ∈ ball C g h v i) : depth C g h v w ≤ i := by
  classical
  unfold depth
  have H : ∃ j,w ∈ ball C g h v j := ⟨i,hw⟩
  rw [dite_eq_left H]
  exact Nat.find_min' H hw

theorem depth_mem {C : Finset α} {g h : α → β} {v w : β} {i : ℕ}
    (hw : w ∈ ball C g h v i) : w ∈ ball C g h v (depth C g h v w) := by
  classical
  unfold depth
  have H : ∃ j,w ∈ ball C g h v j := ⟨i,hw⟩
  rw [dite_eq_left H]
  exact Nat.find_spec H

theorem depth_root (C : Finset α) (g h : α → β) (v : β) :
    depth C g h v v=0 := by
  exact Nat.eq_zero_of_le_zero (depth_le (i:=0) (mem_singleton_self v))

theorem exists_parent_edge {C : Finset α} {g h : α → β} {v w : β} {i : ℕ}
    (hw : w ∈ ball C g h v i) (hne : w ≠ v) :
    ∃ e ∈ edgeInside C g h (ball C g h v i), ∃ z ∈ ball C g h v i,
      depth C g h v z < depth C g h v w ∧ ((g e=w ∧ h e=z) ∨ (h e=w ∧ g e=z)) := by
  classical
  have hd := depth_le hw
  have hm := depth_mem hw
  cases he : depth C g h v w with
  | zero =>
    rw [he] at hm
    exact (hne (mem_singleton.mp hm)).elim
  | succ j =>
    have hj : j < i := by omega
    have hnot : w ∉ ball C g h v j := by
      intro H
      have := depth_le H
      omega
    rw [he] at hm
    change w ∈ ball C g h v j ∪ edgeVertices (edgeIncident C g h (ball C g h v j)) g h at hm
    rcases mem_union.mp ((mem_union.mp hm).resolve_left hnot) with H|H
    · obtain ⟨e,he',hew⟩ := mem_image.mp H
      have hinc := (mem_filter.mp he').2
      have hz : h e ∈ ball C g h v j := hinc.resolve_left (by simpa [hew] using hnot)
      have hz' := ball_mono C g h v hj.le hz
      have hE := edgeIncident_inside_ball C g h v j he'
      have HE : e ∈ edgeInside C g h (ball C g h v i) :=
        mem_filter.mpr ⟨edgeInside_subset C g h _ hE,by simpa [hew] using hw,hz'⟩
      exact ⟨e,HE,h e,hz',Nat.lt_succ_of_le (depth_le hz),Or.inl ⟨hew,rfl⟩⟩
    · obtain ⟨e,he',hew⟩ := mem_image.mp H
      have hinc := (mem_filter.mp he').2
      have hz : g e ∈ ball C g h v j := hinc.resolve_right (by simpa [hew] using hnot)
      have hz' := ball_mono C g h v hj.le hz
      have hE := edgeIncident_inside_ball C g h v j he'
      have HE : e ∈ edgeInside C g h (ball C g h v i) :=
        mem_filter.mpr ⟨edgeInside_subset C g h _ hE,hz',by simpa [hew] using hw⟩
      exact ⟨e,HE,g e,hz',Nat.lt_succ_of_le (depth_le hz),Or.inr ⟨hew,rfl⟩⟩

def chain (p : β → β) (v : β) : ℕ → Finset β
  | 0 => {v}
  | i + 1 => insert v (chain p (p v) i)

theorem chain_self (p : β → β) (v : β) (i : ℕ) : v ∈ chain p v i := by
  cases i <;> simp [chain]

theorem chain_card (p : β → β) (v : β) (i : ℕ) : (chain p v i).card ≤ i + 1 := by
  induction i generalizing v with
  | zero => simp [chain]
  | succ i ih =>
    exact (card_insert_le _ _).trans (by have := ih (p v); omega)

theorem chain_closed {W : Finset β} {p : β → β} {dep : β → ℕ} {root : β}
    (hp : ∀ v ∈ W,p v ∈ W) (hroot:p root=root) (hdep0:dep root=0)
    (hdec : ∀ v ∈ W,v ≠ root → dep (p v) < dep v) :
    ∀ i v,v ∈ W → dep v ≤ i → root ∈ chain p v i ∧ chain p v i ⊆ W ∧ ∀ w ∈ chain p v i,p w ∈ chain p v i := by
  intro i
  induction i with
  | zero =>
    intro v hv hd
    have H : v=root := by
      by_contra hn
      have := hdec v hv hn
      omega
    subst v
    simp [chain,hroot,hv]
  | succ i ih =>
    intro v hv hd
    have hd' : dep (p v) ≤ i := by
      by_cases H : v=root
      · rw [H,hroot,hdep0]; omega
      · have := hdec v hv H
        omega
    obtain ⟨hr,hs,hc⟩ := ih (p v) (hp v hv) hd'
    refine ⟨mem_insert_of_mem hr,insert_subset_iff.mpr ⟨hv,hs⟩,?_⟩
    intro w hw
    rcases mem_insert.mp hw with H|H
    · rw [H]
      exact mem_insert_of_mem (chain_self p (p v) i)
    · exact mem_insert_of_mem (hc w H)


theorem parent_edge_inj {B : Finset β} {v : β} {e : β → α} {p : β → β}
    {g h : α → β} {dep : β → ℕ}
    (H : ∀ w ∈ B.erase v, dep (p w) < dep w ∧
      ((g (e w)=w ∧ h (e w)=p w) ∨ (h (e w)=w ∧ g (e w)=p w))) :
    Set.InjOn e ↑(B.erase v) := by
  intro x hx y hy he
  obtain ⟨hdx,hx'⟩ := H x hx
  obtain ⟨hdy,hy'⟩ := H y hy
  rw [←he] at hy'
  rcases hx' with ⟨hxg,hxh⟩|⟨hxh,hxg⟩ <;>
    rcases hy' with ⟨hyg,hyh⟩|⟨hyh,hyg⟩
  · exact hxg.symm.trans hyg
  · have Hx : p x=y := hxh.symm.trans hyh
    have Hy : p y=x := hyg.symm.trans hxg
    rw [Hx] at hdx
    rw [Hy] at hdy
    omega
  · have Hx : p x=y := hxg.symm.trans hyg
    have Hy : p y=x := hyh.symm.trans hxh
    rw [Hx] at hdx
    rw [Hy] at hdy
    omega
  · exact hxh.symm.trans hyh

theorem excess_ball_gadget [DecidableEq α] {C : Finset α} {g h : α → β}
    {v : β} {i : ℕ} (hExcess : (ball C g h v i).card <
      (edgeInside C g h (ball C g h v i)).card) :
    ∃ G ⊆ C, G.card ≤ 4*i+2 ∧ (edgeVertices G g h).card < G.card := by
  classical
  let B := ball C g h v i
  let E := edgeInside C g h B
  let dep := depth C g h v
  have hv : v∈B := ball_root C g h v i
  change B.card < E.card at hExcess
  have hEne : E.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hExcess)
  obtain ⟨default,hd⟩ := hEne
  have H (w : β) (hw : w∈B.erase v) :
      ∃ e∈E, ∃ z∈B, dep z < dep w ∧
        ((g e=w ∧ h e=z) ∨ (h e=w ∧ g e=z)) :=
    exists_parent_edge (mem_erase.mp hw).2 (mem_erase.mp hw).1
  let edge := fun w : β => if hw : w∈B.erase v then Classical.choose (H w hw) else default
  let par := fun w : β => if hw : w∈B.erase v then
      Classical.choose (Classical.choose_spec (H w hw)).2 else v
  have hp (w : β) (hw : w∈B.erase v) :
      edge w∈E ∧ par w∈B ∧ dep (par w) < dep w ∧
        ((g (edge w)=w ∧ h (edge w)=par w) ∨ (h (edge w)=w ∧ g (edge w)=par w)) := by
    have H₁ := Classical.choose_spec (H w hw)
    have H₂ := Classical.choose_spec H₁.2
    simp only [edge,par,dite_eq_left hw]
    exact ⟨H₁.1,H₂⟩
  have hpar0 : par v=v := by simp [par]
  have hdep0 : dep v=0 := depth_root C g h v
  have hpar : ∀ w∈B,par w∈B := by
    intro w hw
    by_cases H : w=v
    · simpa [H,hpar0] using hv
    · exact (hp w (mem_erase.mpr ⟨H,hw⟩)).2.1
  have hdec : ∀ w∈B,w ≠ v → dep (par w) < dep w :=
    fun w hw hne => (hp w (mem_erase.mpr ⟨hne,hw⟩)).2.2.1
  have hinj : Set.InjOn edge ↑(B.erase v) := parent_edge_inj
    (fun w hw=>⟨(hp w hw).2.2.1,(hp w hw).2.2.2⟩)
  let T := (B.erase v).image edge
  have hTE : T⊆E := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact (hp w hw).1
  have hTc : T.card=B.card-1 := by rw [card_image_of_injOn hinj,card_erase_of_mem hv]
  have hBpos : 0<B.card := card_pos.mpr ⟨v,hv⟩
  have hdiff : 2 ≤ (E\T).card := by
    rw [card_sdiff_of_subset hTE,hTc]
    omega
  obtain ⟨F,hF,hFc⟩ := exists_subset_card_eq hdiff
  have hFE : F⊆E := hF.trans sdiff_subset
  let V0 := edgeVertices F g h
  have hV0B : V0⊆B := (edgeVertices_mono g h hFE).trans (edgeVertices_subset_inside C g h B)
  have hV0c : V0.card≤4 := by
    calc
      _ ≤ (F.image g).card+(F.image h).card := card_union_le _ _
      _ ≤ F.card+F.card := Nat.add_le_add card_image_le card_image_le
      _ = _ := by omega
  let U := V0.biUnion (fun w => chain par w i)
  have hV0chain : ∀ w∈V0,v∈chain par w i ∧ chain par w i⊆B ∧
      ∀ z∈chain par w i,par z∈chain par w i := by
    intro w hw
    exact chain_closed hpar hpar0 hdep0 hdec i w (hV0B hw) (depth_le (hV0B hw))
  have hV0U : V0⊆U := fun w hw => mem_biUnion.mpr ⟨w,hw,chain_self _ _ _⟩
  have hvU : v∈U := by
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<F.card)
    have H : g a∈V0 := mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩)
    exact mem_biUnion.mpr ⟨g a,H,(hV0chain _ H).1⟩
  have hUB : U⊆B := by
    intro z hz
    obtain ⟨w,hw,hzw⟩ := mem_biUnion.mp hz
    exact (hV0chain w hw).2.1 hzw
  have hUc : (U.erase v).card≤4*i := by
    have H : U.erase v⊆V0.biUnion (fun w => (chain par w i).erase v) := by
      intro z hz
      obtain ⟨w,hw,hz'⟩ := mem_biUnion.mp (mem_erase.mp hz).2
      exact mem_biUnion.mpr ⟨w,hw,mem_erase.mpr ⟨(mem_erase.mp hz).1,hz'⟩⟩
    calc
      _ ≤ (V0.biUnion (fun w => (chain par w i).erase v)).card := card_le_card H
      _ ≤ ∑ w∈V0,((chain par w i).erase v).card := card_biUnion_le
      _ ≤ ∑ w∈V0,i := by
        apply sum_le_sum
        intro w hw
        rw [card_erase_of_mem (hV0chain w hw).1]
        have := chain_card par w i
        omega
      _ ≤ 4*i := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hV0c
  have hUpar : ∀ w∈U,par w∈U := by
    intro w hw
    obtain ⟨z,hz,hwz⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨z,hz,(hV0chain z hz).2.2 w hwz⟩
  let T0 := (U.erase v).image edge
  have hT0T : T0⊆T := image_subset_image (fun w hw =>
    mem_erase.mpr ⟨(mem_erase.mp hw).1,hUB (mem_erase.mp hw).2⟩)
  have hT0c : T0.card=(U.erase v).card := card_image_of_injOn (hinj.mono (by
    intro w hw
    exact mem_erase.mpr ⟨(mem_erase.mp hw).1,hUB (mem_erase.mp hw).2⟩))
  have hT0U : edgeVertices T0 g h⊆U := by
    intro z hz
    rcases mem_union.mp hz with H|H <;>
      obtain ⟨e,he,rfl⟩ := mem_image.mp H <;>
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    · have hwU := (mem_erase.mp hw).2
      have hwB : w∈B.erase v := mem_erase.mpr ⟨(mem_erase.mp hw).1,hUB hwU⟩
      rcases (hp w hwB).2.2.2 with ⟨H,_⟩|⟨_,H⟩
      · exact H.symm ▸ hwU
      · exact H.symm ▸ hUpar w hwU
    · have hwU := (mem_erase.mp hw).2
      have hwB : w∈B.erase v := mem_erase.mpr ⟨(mem_erase.mp hw).1,hUB hwU⟩
      rcases (hp w hwB).2.2.2 with ⟨_,H⟩|⟨H,_⟩
      · exact H.symm ▸ hUpar w hwU
      · exact H.symm ▸ hwU
  have hdis : Disjoint T0 F := disjoint_left.mpr (fun x hx hf =>
    (mem_sdiff.mp (hF hf)).2 (hT0T hx))
  let G := T0∪F
  have hGc : G.card=(U.erase v).card+2 := by rw [card_union_of_disjoint hdis,hT0c,hFc]
  have hGU : edgeVertices G g h⊆U := by
    rw [show G=T0∪F from rfl,edgeVertices_union]
    exact union_subset hT0U hV0U
  have hGsub : G⊆C := union_subset ((hT0T.trans hTE).trans (edgeInside_subset C g h B))
    (hFE.trans (edgeInside_subset C g h B))
  refine ⟨G,hGsub,by omega,?_⟩
  have J := card_le_card hGU
  rw [card_erase_of_mem hvU] at hGc
  have Hpos := card_pos.mpr (show U.Nonempty from ⟨v,hvU⟩)
  omega

end Erdos983Intermediate.Growth
