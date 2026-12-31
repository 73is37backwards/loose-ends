module
public import problems.erdos_0983.lean.growth.GraphParent
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem graph_small_gadget (C : Finset α) (g h : α → β) (V : Finset β)
    {d l : ℕ} (hV : edgeVertices C g h ⊆ V)
    (hE : d*V.card < C.card) (hpaths : V.card < (d/2)^l) :
    ∃ G ⊆ C, G.card ≤ 4*l+2 ∧ (edgeVertices G g h).card < G.card := by
  obtain ⟨W,hWV,hW,hcount,hdeg⟩ := graph_prune C g h V d hV hE
  obtain ⟨v,hv⟩ := hW
  obtain ⟨i,hi,he⟩ := exists_excess_ball
    (C:=edgeInside C g h W) (g:=g) (h:=h) (v:=v) (l:=l)
    (edgeVertices_subset_inside C g h W) hv hdeg ((card_le_card hWV).trans_lt hpaths)
  obtain ⟨G,hG,hGc,hGexc⟩ := excess_ball_gadget he
  exact ⟨G,hG.trans (edgeInside_subset C g h W),hGc.trans (by omega),hGexc⟩

theorem graph_collect_gadgets (C : Finset α) (g h : α → β) (V : Finset β)
    {d l y r : ℕ} (hV : edgeVertices C g h ⊆ V)
    (hpaths : V.card < (d/2)^l)
    (hE : d*V.card+r+(4*l+2)<C.card)
    (hpay : 8*(4*l+2)*y≤r) (hy : 4*l+2≤y) :
    ∃ B⊆C, r<B.card ∧ (edgeVertices B g h).card≤r-2*y := by
  classical
  let M := 4*l+2
  let good := C.powerset.filter (fun B=>B.card≤r+M ∧
    M*(edgeVertices B g h).card+B.card≤M*B.card)
  have hgood : good.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [edgeVertices]⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image good Finset.card hgood
  have hB' := mem_filter.mp hB
  have hBC : B⊆C := mem_powerset.mp hB'.1
  have hBsize := hB'.2.1
  have hBinv := hB'.2.2
  change M*(edgeVertices B g h).card+B.card≤M*B.card at hBinv
  have hBr : r < B.card := by
    by_contra! hsmall
    let C' := C \ B
    have hc : d*V.card < C'.card := by
      change d*V.card < (C \ B).card
      rw [card_sdiff_of_subset hBC]
      omega
    obtain ⟨G,hG,hGc,hGexc⟩ := graph_small_gadget C' g h V
      ((edgeVertices_mono g h sdiff_subset).trans hV) hc hpaths
    have hGpos : 0<G.card := (Nat.zero_le _).trans_lt hGexc
    have hdis : Disjoint B G := disjoint_left.mpr
      (fun a ha hg=>(mem_sdiff.mp (hG hg)).2 ha)
    have hUG : B∪G⊆C := union_subset hBC (hG.trans sdiff_subset)
    have hUC : (B∪G).card=B.card+G.card := card_union_of_disjoint hdis
    have hGinv : M*(edgeVertices G g h).card+G.card≤M*G.card := by
      have H : M*((edgeVertices G g h).card+1)≤M*G.card :=
        Nat.mul_le_mul_left M (by omega)
      rw [Nat.mul_add,mul_one] at H
      change G.card≤M at hGc
      omega
    have hUinv : M*(edgeVertices (B∪G) g h).card+(B∪G).card≤M*(B∪G).card := by
      rw [edgeVertices_union,hUC]
      have H := Nat.mul_le_mul_left M (card_union_le (edgeVertices B g h) (edgeVertices G g h))
      rw [Nat.mul_add] at H
      rw [Nat.mul_add]
      omega
    have hU : B∪G∈good := mem_filter.mpr ⟨mem_powerset.mpr hUG,by
      refine ⟨?_,hUinv⟩
      rw [hUC]
      change G.card≤M at hGc
      omega⟩
    have H := hmax _ hU
    rw [hUC] at H
    omega
  refine ⟨B,hBC,hBr,?_⟩
  have hpos : 0<M := by dsimp [M]; omega
  have H : M*(edgeVertices B g h).card + 8*M*y≤M*(r+M) := by
    have J := Nat.mul_le_mul_left M hBsize
    change 8*M*y≤r at hpay
    omega
  have H' : M*((edgeVertices B g h).card+8*y)≤M*(r+M) := by
    rw [Nat.mul_add]
    convert H using 1
    ring
  have H'' := Nat.le_of_mul_le_mul_left H' hpos
  change M≤y at hy
  omega

theorem multigraph_sparse_gadgets (C : Finset ℕ) (g h : ℕ → ℕ)
    (V : Finset (Sum ℕ ℕ)) {d l y r : ℕ}
    (hend : ∀ a∈C, Sum.inl (g a)∈V ∧ Sum.inr (h a)∈V)
    (hpaths : V.card < (d/2)^l)
    (hE : 2*d*V.card+r+(4*l+2)<C.card)
    (hpay : 8*(4*l+2)*y≤r) (hy : 4*l+2≤y) :
    ∃ B⊆C, r<B.card ∧ (B.image g).card+(B.image h).card≤r-2*y := by
  let g' : ℕ → Sum ℕ ℕ := fun a=>Sum.inl (g a)
  let h' : ℕ → Sum ℕ ℕ := fun a=>Sum.inr (h a)
  have hV : edgeVertices C g' h'⊆V := by
    intro w hw
    rcases mem_union.mp hw with H|H <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp H
    · exact (hend a ha).1
    · exact (hend a ha).2
  obtain ⟨B,hB,hBr,hBc⟩ := graph_collect_gadgets C g' h' V hV hpaths (by nlinarith) hpay hy
  have H : edgeVertices B g' h'=(B.image g).image Sum.inl∪(B.image h).image Sum.inr := by
    simp [edgeVertices,g',h',image_image,Function.comp_def]
  have hdis : Disjoint ((B.image g).image (Sum.inl : ℕ→Sum ℕ ℕ))
      ((B.image h).image Sum.inr) := disjoint_left.mpr (by simp)
  rw [H,card_union_of_disjoint hdis,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective] at hBc
  exact ⟨B,hB,hBr,hBc⟩

end Erdos983Intermediate.Growth
