module
public import problems.dense_cyclic_sums.lean.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G C : Type*} [DecidableEq G] [DecidableEq C]

def coveredX (M : Finset (Edge G C)) : Finset C := M.image Prod.fst

def coveredY (M : Finset (Edge G C)) : Finset G := M.image (fun e => e.2.1)

def coveredZ (M : Finset (Edge G C)) : Finset G := M.image (fun e => e.2.2)

namespace IsMatching

variable {M N : Finset (Edge G C)}

omit [DecidableEq G] in
theorem card_coveredX (h : IsMatching M) : (coveredX M).card=M.card := by
  unfold coveredX
  exact card_image_of_injOn fun a ha b hb hab => h.injX a ha b hb hab

omit [DecidableEq C] in
theorem card_coveredY (h : IsMatching M) : (coveredY M).card=M.card := by
  unfold coveredY
  exact card_image_of_injOn fun a ha b hb hab => h.injY a ha b hb hab

omit [DecidableEq C] in
theorem card_coveredZ (h : IsMatching M) : (coveredZ M).card=M.card := by
  unfold coveredZ
  exact card_image_of_injOn fun a ha b hb hab => h.injZ a ha b hb hab

omit [DecidableEq G] [DecidableEq C] in
theorem mono (h : IsMatching N) (hs : M⊆N) : IsMatching M :=
  ⟨fun a ha b hb => h.injX a (hs ha) b (hs hb),
   fun a ha b hb => h.injY a (hs ha) b (hs hb),
   fun a ha b hb => h.injZ a (hs ha) b (hs hb)⟩

private theorem injOn_union {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N : Finset A} {f : A→B}
    (hm : ∀ a∈M,∀ b∈M,f a=f b→a=b) (hn : ∀ a∈N,∀ b∈N,f a=f b→a=b)
    (hd : Disjoint (M.image f) (N.image f)) : ∀ a∈M∪N,∀ b∈M∪N,f a=f b→a=b := by
  intro a ha b hb hab
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact hm a ha b hb hab
  · exact False.elim (Finset.disjoint_left.mp hd (mem_image_of_mem f ha) (by rw [hab]; exact mem_image_of_mem f hb))
  · exact False.elim (Finset.disjoint_left.mp hd (mem_image_of_mem f hb) (by rw [← hab]; exact mem_image_of_mem f ha))
  · exact hn a ha b hb hab

theorem union (hm : IsMatching M) (hn : IsMatching N)
    (hx : Disjoint (coveredX M) (coveredX N))
    (hy : Disjoint (coveredY M) (coveredY N))
    (hz : Disjoint (coveredZ M) (coveredZ N)) : IsMatching (M ∪ N) := by
  exact ⟨fun a ha b hb => injOn_union (fun x hx y hy => hm.injX x hx y hy)
    (fun x hx y hy => hn.injX x hx y hy) hx a ha b hb,
    fun a ha b hb => injOn_union (fun x hx y hy => hm.injY x hx y hy)
    (fun x hx y hy => hn.injY x hx y hy) hy a ha b hb,
    fun a ha b hb => injOn_union (fun x hx y hy => hm.injZ x hx y hy)
    (fun x hx y hy => hn.injZ x hx y hy) hz a ha b hb⟩

end IsMatching

@[simp] theorem coveredX_union (M N : Finset (Edge G C)) :
    coveredX (M∪N)=coveredX M∪coveredX N := image_union _ _
@[simp] theorem coveredY_union (M N : Finset (Edge G C)) :
    coveredY (M∪N)=coveredY M∪coveredY N := image_union _ _
@[simp] theorem coveredZ_union (M N : Finset (Edge G C)) :
    coveredZ (M∪N)=coveredZ M∪coveredZ N := image_union _ _

/-- Deleting any prescribed vertex sets, while retaining the occurrence labels. -/
def DenseInstance.removeParts (I : DenseInstance G C) (A : Finset C) (B D : Finset G) :
    DenseInstance G C := ⟨I.label,I.X\A,I.Y\B,I.Z\D⟩

def DenseInstance.residual (I : DenseInstance G C) (M : Finset (Edge G C)) :
    DenseInstance G C := I.removeParts (coveredX M) (coveredY M) (coveredZ M)

theorem DenseInstance.support_removeParts_lower (I : DenseInstance G C)
    (A : Finset C) (B D : Finset G) :
    I.support.card ≤ (I.removeParts A B D).support.card + A.card := by
  have hh : I.support ⊆ (I.removeParts A B D).support ∪ A.image I.label := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    by_cases h : x ∈ A
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,h⟩))
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

variable [AddCommGroup G]

theorem coveredX_subset {I : DenseInstance G C} {M : Finset (Edge G C)}
    (h : M⊆I.edges) : coveredX M⊆I.X := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact (I.mem_edges e).mp (h he) |>.1

omit [DecidableEq C] in
theorem coveredY_subset {I : DenseInstance G C} {M : Finset (Edge G C)}
    (h : M⊆I.edges) : coveredY M⊆I.Y := by
  intro y hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  exact (I.mem_edges e).mp (h he) |>.2.1

omit [DecidableEq C] in
theorem coveredZ_subset {I : DenseInstance G C} {M : Finset (Edge G C)}
    (h : M⊆I.edges) : coveredZ M⊆I.Z := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  exact (I.mem_edges e).mp (h he) |>.2.2.1

theorem DenseInstance.removeParts_edges_subset (I : DenseInstance G C)
    (A : Finset C) (B D : Finset G) : (I.removeParts A B D).edges ⊆ I.edges := by
  intro e he
  have h := (I.removeParts A B D).mem_edges e |>.mp he
  exact (I.mem_edges e).mpr ⟨(mem_sdiff.mp h.1).1,(mem_sdiff.mp h.2.1).1,
    (mem_sdiff.mp h.2.2.1).1,h.2.2.2⟩

theorem coveredX_residual_disjoint {I : DenseInstance G C} {M N : Finset (Edge G C)}
    (hN : N⊆(I.residual M).edges) : Disjoint (coveredX M) (coveredX N) := by
  exact Finset.disjoint_left.mpr fun x hx hx' =>
    (mem_sdiff.mp (coveredX_subset hN hx')).2 hx

theorem coveredY_residual_disjoint {I : DenseInstance G C} {M N : Finset (Edge G C)}
    (hN : N⊆(I.residual M).edges) : Disjoint (coveredY M) (coveredY N) := by
  exact Finset.disjoint_left.mpr fun x hx hx' =>
    (mem_sdiff.mp (coveredY_subset hN hx')).2 hx

theorem coveredZ_residual_disjoint {I : DenseInstance G C} {M N : Finset (Edge G C)}
    (hN : N⊆(I.residual M).edges) : Disjoint (coveredZ M) (coveredZ N) := by
  exact Finset.disjoint_left.mpr fun x hx hx' =>
    (mem_sdiff.mp (coveredZ_subset hN hx')).2 hx

theorem matching_union_residual {I : DenseInstance G C} {M N : Finset (Edge G C)}
    (hM : M⊆I.edges) (hm : IsMatching M)
    (hN : N⊆(I.residual M).edges) (hn : IsMatching N) :
    M∪N⊆I.edges ∧ IsMatching (M∪N) ∧ (M∪N).card=M.card+N.card := by
  refine ⟨union_subset hM (hN.trans (I.removeParts_edges_subset _ _ _)),
    hm.union hn (coveredX_residual_disjoint hN) (coveredY_residual_disjoint hN)
      (coveredZ_residual_disjoint hN),?_⟩
  apply card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun e he hn => Finset.disjoint_left.mp
    (coveredX_residual_disjoint hN) (mem_image_of_mem Prod.fst he) (mem_image_of_mem Prod.fst hn)

theorem DenseInstance.residual_cardX {I : DenseInstance G C} {M : Finset (Edge G C)}
    (hM : M⊆I.edges) (hm : IsMatching M) :
    (I.residual M).X.card=I.X.card-M.card := by
  unfold residual removeParts
  rw [card_sdiff_of_subset (coveredX_subset hM), hm.card_coveredX]

theorem DenseInstance.residual_cardY {I : DenseInstance G C} {M : Finset (Edge G C)}
    (hM : M⊆I.edges) (hm : IsMatching M) :
    (I.residual M).Y.card=I.Y.card-M.card := by
  unfold residual removeParts
  rw [card_sdiff_of_subset (coveredY_subset hM), hm.card_coveredY]

theorem DenseInstance.residual_cardZ {I : DenseInstance G C} {M : Finset (Edge G C)}
    (hM : M⊆I.edges) (hm : IsMatching M) :
    (I.residual M).Z.card=I.Z.card-M.card := by
  unfold residual removeParts
  rw [card_sdiff_of_subset (coveredZ_subset hM), hm.card_coveredZ]

/-- Total group charge, zero for any instance with a complete matching. -/
def DenseInstance.charge (I : DenseInstance G C) : G :=
  (∑ x ∈ I.X, I.label x)+(∑ y ∈ I.Y, y) - ∑ z ∈ I.Z, z

theorem matching_charge {I : DenseInstance G C} {M : Finset (Edge G C)}
    (hM : M⊆I.edges) (hm : IsMatching M) :
    (∑ x ∈ coveredX M, I.label x)+(∑ y ∈ coveredY M, y)=∑ z ∈ coveredZ M, z := by
  rw [coveredX, coveredY, coveredZ,
    sum_image (fun _ ha _ hb => hm.injX _ ha _ hb),
    sum_image (fun _ ha _ hb => hm.injY _ ha _ hb),
    sum_image (fun _ ha _ hb => hm.injZ _ ha _ hb), ← sum_add_distrib]
  exact sum_congr rfl fun e he => (I.mem_edges e).mp (hM he) |>.2.2.2

theorem DenseInstance.charge_residual {I : DenseInstance G C} {M : Finset (Edge G C)}
    (hM : M⊆I.edges) (hm : IsMatching M) : (I.residual M).charge=I.charge := by
  have hx := sum_sdiff (coveredX_subset hM) (f := I.label)
  have hy := sum_sdiff (coveredY_subset hM) (f := id)
  have hz := sum_sdiff (coveredZ_subset hM) (f := id)
  have hcharge := matching_charge hM hm
  unfold charge residual removeParts
  dsimp at hx hy hz ⊢
  rw [← hx, ← hy, ← hz, ← hcharge]
  abel

end DenseCyclicSums
