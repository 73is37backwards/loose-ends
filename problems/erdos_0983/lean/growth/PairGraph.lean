module
public import problems.erdos_0983.lean.growth.GraphGadgets
public import problems.erdos_0983.lean.Core
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset

noncomputable section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def pairUsed (E : Finset (α × α)) : Finset α := E.image Prod.fst ∪ E.image Prod.snd

theorem pairUsed_card (E : Finset (α × α))
    (hf : Set.InjOn Prod.fst (E : Set (α × α)))
    (hs : Set.InjOn Prod.snd (E : Set (α × α)))
    (hd : Disjoint (E.image Prod.fst) (E.image Prod.snd)) :
    (pairUsed E).card = 2*E.card := by
  rw [pairUsed,card_union_of_disjoint hd,card_image_of_injOn hf,card_image_of_injOn hs]
  omega

theorem exists_fiber_pairs (C : Finset α) (p : α → β) :
    ∃ E : Finset (α × α),
      (∀ e∈E, e.1∈C ∧ e.2∈C ∧ p e.1=p e.2 ∧ e.1≠e.2) ∧
      Set.InjOn Prod.fst (E : Set (α × α)) ∧
      Set.InjOn Prod.snd (E : Set (α × α)) ∧
      Disjoint (E.image Prod.fst) (E.image Prod.snd) ∧
      C.card ≤ 2*E.card+(C.image p).card := by
  classical
  let valid := (C ×ˢ C).powerset.filter (fun (E : Finset (α × α)) =>
    (∀ e∈E, p e.1=p e.2 ∧ e.1≠e.2) ∧
      Set.InjOn Prod.fst (E : Set (α × α)) ∧
      Set.InjOn Prod.snd (E : Set (α × α)) ∧
      Disjoint (E.image Prod.fst) (E.image Prod.snd))
  have hv : valid.Nonempty := ⟨∅,by simp [valid,Set.InjOn]⟩
  obtain ⟨E,hE,hmax⟩ := exists_max_image valid card hv
  have h' := mem_filter.mp hE
  have hsub : E⊆C ×ˢ C := mem_powerset.mp h'.1
  obtain ⟨he,hf,hs,hd⟩ := h'.2
  have hu : pairUsed E ⊆ C := by
    intro a ha
    rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact (mem_product.mp (hsub he)).1
    · exact (mem_product.mp (hsub he)).2
  have hleft : Set.InjOn p (↑(C \ pairUsed E) : Set α) := by
    intro a ha b hb hab
    by_contra hne
    have ha' := mem_sdiff.mp ha
    have hb' := mem_sdiff.mp hb
    have haf : a∉E.image Prod.fst := fun H => ha'.2 (mem_union_left _ H)
    have has : a∉E.image Prod.snd := fun H => ha'.2 (mem_union_right _ H)
    have hbf : b∉E.image Prod.fst := fun H => hb'.2 (mem_union_left _ H)
    have hbs : b∉E.image Prod.snd := fun H => hb'.2 (mem_union_right _ H)
    have habE : (a,b)∉E := fun H=>haf (mem_image_of_mem _ H)
    have hnew : insert (a,b) E ∈ valid := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_product.mpr ⟨ha'.1,hb'.1⟩) hsub),?_,?_,?_,?_⟩
      · intro e he'
        rcases mem_insert.mp he' with rfl|he'
        · exact ⟨hab,hne⟩
        · exact he e he'
      · intro x hx z hz H
        rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hz with rfl|hz
        · rfl
        · exact (haf (mem_image.mpr ⟨z,hz,H.symm⟩)).elim
        · exact (haf (mem_image.mpr ⟨x,hx,H⟩)).elim
        · exact hf hx hz H
      · intro x hx z hz H
        rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hz with rfl|hz
        · rfl
        · exact (hbs (mem_image.mpr ⟨z,hz,H.symm⟩)).elim
        · exact (hbs (mem_image.mpr ⟨x,hx,H⟩)).elim
        · exact hs hx hz H
      · rw [image_insert,image_insert]
        exact disjoint_insert_left.mpr ⟨by simpa [hne] using has,
          disjoint_insert_right.mpr ⟨hbf,hd⟩⟩
    have H := hmax _ hnew
    rw [card_insert_of_notMem habE] at H
    omega
  refine ⟨E,?_,hf,hs,hd,?_⟩
  · intro e he'
    exact ⟨(mem_product.mp (hsub he')).1,(mem_product.mp (hsub he')).2,(he e he').1,(he e he').2⟩
  · have H := card_le_card (image_mono (f:=p) (sdiff_subset (s:=C) (t:=pairUsed E)))
    rw [card_image_of_injOn hleft,card_sdiff_of_subset hu,pairUsed_card E hf hs hd] at H
    have J := card_le_card hu
    rw [pairUsed_card E hf hs hd] at J
    omega

theorem paired_edges_extract (C : Finset α) (E : Finset (α × α)) (p q : α → β)
    (W Q : Finset β) {d l y R : ℕ}
    (hEp : ∀ e∈E, e.1∈C ∧ e.2∈C ∧ p e.1=p e.2 ∧ e.1≠e.2)
    (hfst : Set.InjOn Prod.fst (E : Set (α × α)))
    (hsnd : Set.InjOn Prod.snd (E : Set (α × α)))
    (hd : Disjoint (E.image Prod.fst) (E.image Prod.snd))
    (hQ : ∀ a∈C,q a∈Q)
    (hpaths : 2*Q.card < (d/2)^l)
    (hE : 2*d*Q.card+R+(4*l+2)<E.card)
    (hpay : 8*(4*l+2)*y≤R) (hy : 4*l+2≤y)
    (hW : W.card≤2*y-1) :
    ∃ B⊆C, B.card=2*R+2 ∧ (W ∪ B.image p ∪ B.image q).card≤2*R := by
  classical
  let g : α × α → Sum β β := fun a=>Sum.inl (q a.1)
  let h : α × α → Sum β β := fun a=>Sum.inr (q a.2)
  let V : Finset (Sum β β) := Q.image Sum.inl ∪ Q.image Sum.inr
  have hV : edgeVertices E g h ⊆ V := by
    intro a ha
    rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact mem_union_left _ (mem_image_of_mem _ (hQ _ (hEp e he).1))
    · exact mem_union_right _ (mem_image_of_mem _ (hQ _ (hEp e he).2.1))
  have hVcard : V.card=2*Q.card := by
    unfold V
    rw [card_union_of_disjoint (disjoint_left.mpr (by simp)),
      card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective]
    omega
  have hcount' : d*V.card+R+(4*l+2)<E.card := by
    rw [hVcard]
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hE
  obtain ⟨F,hF,hFR,hFv⟩ := graph_collect_gadgets E g h V hV
    (hVcard.symm ▸ hpaths) hcount' hpay hy
  obtain ⟨G,hG,hGc⟩ := exists_subset_card_eq (show R+1≤F.card by omega)
  have hGE := hG.trans hF
  let B := pairUsed G
  have hBC : B ⊆ C := by
    intro a ha
    rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact (hEp e (hGE he)).1
    · exact (hEp e (hGE he)).2.1
  have hBc : B.card=2*R+2 := by
    have H := pairUsed_card G (hfst.mono hGE) (hsnd.mono hGE)
      (hd.mono (image_mono Prod.fst hGE) (image_mono Prod.snd hGE))
    rw [hGc] at H
    simpa [B,Nat.mul_add] using H
  have hpB : B.image p ⊆ G.image (fun e=>p e.1) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rcases mem_union.mp hx with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact mem_image_of_mem _ he
    · exact mem_image.mpr ⟨e,he,(hEp e (hGE he)).2.2.1⟩
  have hpBc : (B.image p).card≤R+1 :=
    ((card_le_card hpB).trans card_image_le).trans_eq hGc
  have hqG : B.image q = (G.image (fun e=>q e.1)) ∪ (G.image (fun e=>q e.2)) := by
    simp [B,pairUsed,image_union,image_image,Function.comp_def]
  have hGv : edgeVertices G g h = (G.image (fun e=>q e.1)).image Sum.inl ∪
      (G.image (fun e=>q e.2)).image Sum.inr := by
    simp [edgeVertices,g,h,image_image,Function.comp_def]
  have hGvc := (card_le_card (edgeVertices_mono g h hG)).trans hFv
  rw [hGv,card_union_of_disjoint (disjoint_left.mpr (by simp)),
    card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective] at hGvc
  have hqBc : (B.image q).card≤R-2*y := by
    rw [hqG]
    exact (card_union_le _ _).trans hGvc
  refine ⟨B,hBC,hBc,?_⟩
  have H := card_union_le (W ∪ B.image p) (B.image q)
  have J := card_union_le W (B.image p)
  have hRy : 2*y≤R := by nlinarith
  omega

theorem paired_multigraph_extract (C : Finset α) (p q : α → β) (W P Q : Finset β)
    {d l y R : ℕ}
    (hP : ∀ a∈C,p a∈P) (hQ : ∀ a∈C,q a∈Q)
    (hpaths : 2*Q.card < (d/2)^l)
    (hE : 2*(2*d*Q.card+R+(4*l+2))+P.card<C.card)
    (hpay : 8*(4*l+2)*y≤R) (hy : 4*l+2≤y)
    (hW : W.card≤2*y-1) :
    ∃ B⊆C, B.card=2*R+2 ∧ (W ∪ B.image p ∪ B.image q).card≤2*R := by
  obtain ⟨E,hEp,hfst,hsnd,hd,hcount⟩ := exists_fiber_pairs C p
  have hPcard := card_le_card (image_subset_iff.mpr hP : C.image p ⊆ P)
  exact paired_edges_extract C E p q W Q hEp hfst hsnd hd hQ hpaths (by omega) hpay hy hW

theorem witness_of_paired_support {A C W : Finset ℕ} {p q : ℕ→ℕ} {n R : ℕ}
    (hA : A⊆Icc 1 n) (hCA : C⊆A) (hrn : 2*R≤n.primeCounting)
    (hsupp : ∀ a∈C,a.primeFactors⊆W∪{p a,q a})
    (hextract : ∃ B⊆C,B.card=2*R+2 ∧ (W∪B.image p∪B.image q).card≤2*R) :
    Witness A (2*R) := by
  obtain ⟨B,hB,hBc,hW⟩ := hextract
  apply witness_of_small_cover hA (hB.trans hCA) (by omega : 2*R<B.card) hW hrn
  intro a ha z hz
  have H := hsupp a (hB ha) hz
  rcases mem_union.mp H with H|H
  · exact mem_union_left _ (mem_union_left _ H)
  · rcases mem_insert.mp H with rfl|H
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ha))
    · have hq := mem_singleton.mp H
      subst z
      exact mem_union_right _ (mem_image_of_mem _ ha)

#print axioms exists_fiber_pairs
#print axioms paired_edges_extract
#print axioms paired_multigraph_extract
#print axioms witness_of_paired_support

end
end Erdos983Intermediate.Growth
