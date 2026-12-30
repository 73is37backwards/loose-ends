module
public import problems.dense_cyclic_sums.lean.PoolCounting
public import problems.dense_cyclic_sums.lean.ReservePotential
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Reserve pairs have distinct first summands, second summands, and original
sum values, with these original sums outside the output pool. -/
structure IsReserve (P S Y : Finset G) (R : Finset (G×G)) : Prop where
  mem : ∀ a ∈ R, a.1∈S ∧ a.2∈Y ∧ a.1+a.2∉P
  injA : ∀ a ∈ R, ∀ b ∈ R, a.1=b.1 → a=b
  injB : ∀ a ∈ R, ∀ b ∈ R, a.2=b.2 → a=b
  injSum : ∀ a ∈ R, ∀ b ∈ R, a.1+a.2=b.1+b.2 → a=b

/-- All pairs forbidden by a collision with the first, second, or sum
coordinate of a previously selected reserve pair. Each of the three images
has at most `|R|*|G|` elements. -/
def reserveBad (R : Finset (G×G)) : Finset (G×G) :=
  ((R ×ˢ (univ : Finset G)).image (fun e => (e.1.1,e.2))) ∪
  ((R ×ˢ (univ : Finset G)).image (fun e => (e.2,e.1.2))) ∪
  ((R ×ˢ (univ : Finset G)).image (fun e => (e.2,e.1.1+e.1.2-e.2)))

theorem mem_reserveBad {R : Finset (G×G)} {p : G×G} :
    p ∈ reserveBad R ↔ ∃ e ∈ R, p.1=e.1 ∨ p.2=e.2 ∨ p.1+p.2=e.1+e.2 := by
  constructor
  · intro hp
    rcases (Finset.mem_union.mp hp) with h|h
    · rcases (Finset.mem_union.mp h) with h|h
      · obtain ⟨⟨e,b⟩,he,hp'⟩ := Finset.mem_image.mp h
        refine ⟨e,(Finset.mem_product.mp he).1,Or.inl ?_⟩
        exact (congrArg Prod.fst hp').symm
      · obtain ⟨⟨e,a⟩,he,hp'⟩ := Finset.mem_image.mp h
        refine ⟨e,(Finset.mem_product.mp he).1,Or.inr (Or.inl ?_)⟩
        exact (congrArg Prod.snd hp').symm
    · obtain ⟨⟨e,a⟩,he,hp'⟩ := Finset.mem_image.mp h
      refine ⟨e,(Finset.mem_product.mp he).1,Or.inr (Or.inr ?_)⟩
      rw [←hp']
      change a + (e.1 + e.2 - a) = e.1 + e.2
      abel
  · rintro ⟨e,he,h|h|h⟩
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨(e,p.2),Finset.mem_product.mpr ⟨he,mem_univ _⟩,
        Prod.ext h.symm rfl⟩
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨(e,p.1),Finset.mem_product.mpr ⟨he,mem_univ _⟩,
        Prod.ext rfl h.symm⟩
    · apply Finset.mem_union.mpr
      right
      refine Finset.mem_image.mpr ⟨(e,p.1),Finset.mem_product.mpr ⟨he,mem_univ _⟩,
        Prod.ext rfl ?_⟩
      change e.1+e.2-p.1=p.2
      rw [←h]
      abel

theorem reserveBad_card (R : Finset (G×G)) :
    (reserveBad R).card ≤ 3*R.card*Fintype.card G := by
  unfold reserveBad
  have h (f : (G×G)×G → G×G) :
      ((R ×ˢ (univ : Finset G)).image f).card ≤ R.card*Fintype.card G := by
    exact (Finset.card_image_le).trans (by simp)
  exact (Finset.card_union_le _ _).trans
    (Nat.le_trans (Nat.add_le_add (Finset.card_union_le _ _) (le_refl _))
      (by have h1 := h (fun e => (e.1.1,e.2))
          have h2 := h (fun e => (e.2,e.1.2))
          have h3 := h (fun e => (e.2,e.1.1+e.1.2-e.2))
          rw [Nat.mul_assoc]
          omega))

def reserveAvailable (P S Y : Finset G) (R : Finset (G×G)) : Finset (G×G) :=
  (S ×ˢ Y).filter (fun a => a.1+a.2∉P) \ reserveBad R

theorem mem_reserveAvailable {P S Y : Finset G} {R : Finset (G×G)} {a : G×G} :
    a ∈ reserveAvailable P S Y R ↔
      a.1∈S ∧ a.2∈Y ∧ a.1+a.2∉P ∧ a∉reserveBad R := by
  simp [reserveAvailable,and_assoc]

theorem reserveAvailable_disjoint (P S Y : Finset G) (R : Finset (G×G)) :
    Disjoint (reserveAvailable P S Y R) R := by
  apply Finset.disjoint_left.mpr
  intro a ha hr
  exact (mem_reserveAvailable.mp ha).2.2.2 (mem_reserveBad.mpr ⟨a,hr,Or.inl rfl⟩)

theorem reserveAvailable_card (P S Y : Finset G) (R : Finset (G×G)) :
    (reserveAvailable P S Y R).card ≤ Fintype.card G * Fintype.card G := by
  simpa using (Finset.card_le_univ (reserveAvailable P S Y R))

omit [Fintype G] [DecidableEq G] in
theorem reserve_empty (P S Y : Finset G) : IsReserve P S Y (∅ : Finset (G×G)) := by
  constructor <;> simp

theorem reserve_insert {P S Y : Finset G} {R : Finset (G×G)}
    (hR : IsReserve P S Y R) {p : G×G} (hp : p∈reserveAvailable P S Y R) :
    IsReserve P S Y (insert p R) := by
  have hh := mem_reserveAvailable.mp hp
  have hno : ∀ a ∈ R, p.1≠a.1 ∧ p.2≠a.2 ∧ p.1+p.2≠a.1+a.2 := by
    intro a ha
    exact ⟨fun h => hh.2.2.2 (mem_reserveBad.mpr ⟨a,ha,Or.inl h⟩),
      fun h => hh.2.2.2 (mem_reserveBad.mpr ⟨a,ha,Or.inr (Or.inl h)⟩),
      fun h => hh.2.2.2 (mem_reserveBad.mpr ⟨a,ha,Or.inr (Or.inr h)⟩)⟩
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
    · exact hR.mem _ ha
  · intro a ha b hb he
    rcases Finset.mem_insert.mp ha with hA|hA
    · subst a
      rcases Finset.mem_insert.mp hb with hB|hB
      · subst b
        rfl
      · exact False.elim ((hno b hB).1 he)
    · rcases Finset.mem_insert.mp hb with hB|hB
      · subst b
        exact False.elim ((hno a hA).1 he.symm)
      · exact hR.injA a hA b hB he
  · intro a ha b hb he
    rcases Finset.mem_insert.mp ha with hA|hA
    · subst a
      rcases Finset.mem_insert.mp hb with hB|hB
      · subst b
        rfl
      · exact False.elim ((hno b hB).2.1 he)
    · rcases Finset.mem_insert.mp hb with hB|hB
      · subst b
        exact False.elim ((hno a hA).2.1 he.symm)
      · exact hR.injB a hA b hB he
  · intro a ha b hb he
    rcases Finset.mem_insert.mp ha with hA|hA
    · subst a
      rcases Finset.mem_insert.mp hb with hB|hB
      · subst b
        rfl
      · exact False.elim ((hno b hB).2.2 he)
    · rcases Finset.mem_insert.mp hb with hB|hB
      · subst b
        exact False.elim ((hno a hA).2.2 he.symm)
      · exact hR.injSum a hA b hB he

theorem poolGood_card_le_available_add_bad (P S Y : Finset G) (R : Finset (G×G))
    (x y : G) :
    (poolGood P S Y x y).card ≤ ((reserveAvailable P S Y R) ∩ poolGood P S Y x y).card +
      3*R.card*Fintype.card G := by
  let Q := poolGood P S Y x y
  have hsub : Q \ reserveBad R ⊆ reserveAvailable P S Y R ∩ Q := by
    intro a ha
    obtain ⟨haQ,haB⟩ := Finset.mem_sdiff.mp ha
    have H := mem_poolGood.mp haQ
    exact Finset.mem_inter.mpr ⟨mem_reserveAvailable.mpr
      ⟨H.1,H.2.1,H.2.2.2.2.2.2.2,haB⟩,haQ⟩
  change Q.card ≤ (reserveAvailable P S Y R ∩ Q).card + 3*R.card*Fintype.card G
  have he := Finset.card_sdiff_add_card_inter Q (reserveBad R)
  have hi := Finset.card_le_card (Finset.inter_subset_right (s₁:=Q) (s₂:=reserveBad R))
  have hs := Finset.card_le_card hsub
  have hb := reserveBad_card R
  omega

end DenseCyclicSums
