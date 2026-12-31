module
public import problems.erdos_0983.lean.growth.ForestLift
public import problems.erdos_0983.lean.Core
public import problems.erdos_0983.lean.growth.PairGraph
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- A variable-size strict witness, with the size bounded uniformly. -/
def BoundedWitness (A:Finset ℕ) (R:ℕ) : Prop := ∃ s≤R,Witness A s

theorem root_image_eq {C A V:Finset ℕ} {g h:ℕ→ℕ} {L:ℕ}
    (F:RootForest C V g h L) :
    (edgeVertices A g h).image F.root =
    edgeVertices A (F.root∘g) (F.root∘h) := by
  simp [edgeVertices,image_union,image_image]

/-- A selected contracted group with positive surplus lifts to an actual
strict witness. W pays for every remaining factor, including tree edges. -/
theorem forest_lift_witness {C A V T W:Finset ℕ} {g h:ℕ→ℕ} {L n R:ℕ}
    (F:RootForest C V g h L) (hA:A⊆Icc 1 n) (hC:C⊆A) (hT:T⊆A)
    (hdis:Disjoint T F.forestEdges) (hV:edgeVertices T g h⊆V)
    (hsuppT:∀ a∈T,a.primeFactors⊆W∪{g a,h a})
    (hsuppF:∀ a∈F.forestEdges,a.primeFactors⊆W∪{g a,h a})
    (hpay:W.card+(edgeVertices T (F.root∘g) (F.root∘h)).card<T.card)
    (hsize:(2*(L+1)+1)*T.card≤R) (hrn:R≤n.primeCounting) : BoundedWitness A R := by
  obtain ⟨B,U,hTB,hB,hUV,hBU,hcount,hBc⟩ := F.lift_count hdis hV
  have hBA : B⊆A := hB.trans (union_subset hT (F.forestEdges_subset.trans hC))
  rw [root_image_eq F] at hcount
  have hUs : (W∪U).card<B.card := by
    have H := card_union_le W U
    omega
  have hBs : 0<B.card := (Nat.zero_le _).trans_lt hUs
  let s:=B.card-1
  have hs : s≤R := by dsimp [s]; omega
  refine ⟨s,hs,?_⟩
  apply witness_of_small_cover hA hBA (by dsimp [s]; omega) (show (W∪U).card≤s by dsimp [s]; omega) (hs.trans hrn)
  intro a ha
  have hsub : a.primeFactors⊆W∪{g a,h a} := by
    rcases mem_union.mp (hB ha) with H|H
    · exact hsuppT a H
    · exact hsuppF a H
  exact hsub.trans (union_subset_union_right (by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact hBU (mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩))
    · exact hBU (mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩))))

/-- Each disjoint pair of internal contracted rows uses only one root.
The expanded set of originals therefore retains a full unit of surplus
per pair, before paying for the sampled small factors. -/
theorem forest_pair_witness {C A V W:Finset ℕ} {g h:ℕ→ℕ} {L n R:ℕ}
    (F:RootForest C V g h L) (E:Finset (ℕ×ℕ))
    (hA:A⊆Icc 1 n) (hC:C⊆A)
    (hE:∀ e∈E,e.1∈A ∧ e.2∈A)
    (hfst:Set.InjOn Prod.fst (E:Set (ℕ×ℕ))) (hsnd:Set.InjOn Prod.snd (E:Set (ℕ×ℕ)))
    (hd:Disjoint (E.image Prod.fst) (E.image Prod.snd))
    (hnot:∀ e∈E,e.1∉F.forestEdges ∧ e.2∉F.forestEdges)
    (hV:∀ e∈E,g e.1∈V ∧ h e.1∈V ∧ g e.2∈V ∧ h e.2∈V)
    (hroot:∀ e∈E,F.root (g e.1)=F.root (h e.1) ∧
      F.root (g e.1)=F.root (g e.2) ∧ F.root (g e.1)=F.root (h e.2))
    (hsupp:∀ e∈E,e.1.primeFactors⊆W∪{g e.1,h e.1} ∧ e.2.primeFactors⊆W∪{g e.2,h e.2})
    (hsuppF:∀ a∈F.forestEdges,a.primeFactors⊆W∪{g a,h a})
    (hpay:W.card<E.card)
    (hsize:(2*(L+1)+1)*(2*E.card)≤R) (hrn:R≤n.primeCounting) :
    BoundedWitness A R := by
  classical
  let T:=E.image Prod.fst∪E.image Prod.snd
  have hTc : T.card=2*E.card := by
    dsimp [T]
    rw [card_union_of_disjoint hd,card_image_of_injOn hfst,card_image_of_injOn hsnd]
    omega
  have hT : T⊆A := by
    intro a ha
    rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact (hE e he).1
    · exact (hE e he).2
  have hdis : Disjoint T F.forestEdges := disjoint_left.mpr (by
    intro a ha hfa
    rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact (hnot e he).1 hfa
    · exact (hnot e he).2 hfa)
  have hVT : edgeVertices T g h⊆V := by
    intro v hv
    rcases mem_union.mp hv with H|H <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp H
    · rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
      · exact (hV e he).1
      · exact (hV e he).2.2.1
    · rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
      · exact (hV e he).2.1
      · exact (hV e he).2.2.2
  have hsuppT : ∀ a∈T,a.primeFactors⊆W∪{g a,h a} := by
    intro a ha
    rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
    · exact (hsupp e he).1
    · exact (hsupp e he).2
  have hJ : edgeVertices T (F.root∘g) (F.root∘h)⊆E.image (fun e=>F.root (g e.1)) := by
    intro v hv
    rcases mem_union.mp hv with H|H <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp H
    · rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
      · exact mem_image.mpr ⟨e,he,rfl⟩
      · exact mem_image.mpr ⟨e,he,(hroot e he).2.1⟩
    · rcases mem_union.mp ha with H|H <;> obtain ⟨e,he,rfl⟩ := mem_image.mp H
      · exact mem_image.mpr ⟨e,he,(hroot e he).1⟩
      · exact mem_image.mpr ⟨e,he,(hroot e he).2.2⟩
  have hJc := (card_le_card hJ).trans card_image_le
  apply forest_lift_witness F hA hC hT hdis hVT hsuppT hsuppF
  · omega
  · simpa only [hTc] using hsize
  · exact hrn

#print axioms forest_lift_witness
#print axioms forest_pair_witness
end Erdos983Intermediate.Growth
