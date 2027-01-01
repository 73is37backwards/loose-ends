module
public import problems.kovacs_affine_blocking.lean.Construction
@[expose] public section
open Finset
namespace AffineBlocking.General
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {H A : F → Prop} [DecidablePred H] [DecidablePred A]
variable (C : Conditions H A)

def aset (A : F → Prop) [DecidablePred A] : Finset F := univ.filter A
def hset (H : F → Prop) [DecidablePred H] : Finset F := univ.filter H

def sectionSet (H A : F → Prop) [DecidablePred H] [DecidablePred A] (x : F) : Finset (F × F) := univ.filter fun p => layer H A x p.1 p.2

include C in
theorem card_section_zero :
    (sectionSet H A (0 : F)).card =
      Fintype.card F ^ 2 - (aset A).card * (hset H).card := by
  let T : Finset (F × F) := univ.filter fun p => A p.1 ∧ A p.2 ∧ H (p.2/p.1)
  have he : sectionSet H A (0 : F) = univ \ T := by
    ext p
    simp [sectionSet, layer, T]
  have hT : T.card = (aset A).card * (hset H).card := by
    rw [← card_product]
    refine card_bij' (fun p _ => (p.1,p.2/p.1)) (fun p _ => (p.1,p.1*p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp [T, aset, hset] at hp ⊢
      exact ⟨hp.1,hp.2.2⟩
    · intro p hp
      simp [aset, hset] at hp
      simp only [T, mem_filter, mem_univ, true_and]
      refine ⟨hp.1, C.amul hp.1 hp.2, ?_⟩
      simpa only [mul_comm p.1 p.2, mul_div_cancel_right₀ _ (C.an hp.1)] using hp.2
    · intro p hp
      simp [T] at hp
      exact Prod.ext rfl (by field_simp [C.an hp.1])
    · intro p hp
      simp [aset, hset] at hp
      exact Prod.ext rfl (by field_simp [C.an hp.1])
  rw [he, card_sdiff_of_subset (subset_univ _), hT]
  simp [pow_two]

theorem card_section_axis {x : F} (hx : x ≠ 0) (hn : ¬H x) :
    (sectionSet H A x).card = 2 * Fintype.card F - 1 := by
  let Ax : Finset (F × F) := ({0} : Finset F) ×ˢ univ
  let B : Finset (F × F) := (univ.erase 0) ×ˢ ({0} : Finset F)
  have he : sectionSet H A x = Ax ∪ B := by
    ext p
    simp only [sectionSet, mem_filter, mem_univ, true_and, layer, hx, hn, ite_false,
      mem_union, Ax, B, mem_product, mem_singleton, mem_erase, and_true, true_and]
    by_cases hz : p.1 = 0 <;> simp [hz]
  have hd : Disjoint Ax B := by
    rw [disjoint_left]
    intro p hp hq
    simp only [Ax, B, mem_product, mem_singleton, mem_univ, mem_erase, and_true] at hp hq
    exact hq.1 hp
  rw [he, card_union_of_disjoint hd]
  have hF : 0 < Fintype.card F := Fintype.card_pos
  simp [Ax, B]
  omega

include C in
theorem card_section_good {x : F} (hx : H x) :
    (sectionSet H A x).card = Fintype.card F + 2 * (aset A).card := by
  let D : Finset (F × F) := univ.image fun y : F => (y,x*y)
  let Ax : Finset (F × F) := ({0} : Finset F) ×ˢ aset A
  let B : Finset (F × F) := aset A ×ˢ ({0} : Finset F)
  have he : sectionSet H A x = D ∪ Ax ∪ B := by
    ext p
    rcases p with ⟨y,z⟩
    simp [sectionSet, layer, C.hn hx, hx, D, Ax, B, aset, Prod.ext_iff]
    tauto
  have hd : Disjoint D Ax := by
    rw [disjoint_left]
    intro p hp hq
    rcases p with ⟨y,z⟩
    simp [D, Ax, aset, Prod.ext_iff] at hp hq
    obtain ⟨v,hvy,hvz⟩ := hp
    exact C.an hq.1 (by rw [← hq.2, mul_zero])
  have hb : Disjoint (D ∪ Ax) B := by
    rw [disjoint_left]
    intro p hp hq
    rcases p with ⟨y,z⟩
    simp [D,Ax,B,aset,Prod.ext_iff] at hp hq
    rcases hp with ⟨v,hvy,hvz⟩ | ⟨hy,hz⟩
    · exact mul_ne_zero (C.hn hx) (C.an hq.1) hq.2.symm
    · exact C.an hq.1 hz.symm
  rw [he, card_union_of_disjoint hb, card_union_of_disjoint hd]
  have hD : D.card = Fintype.card F := by
    dsimp [D]
    rw [card_image_of_injective]
    · simp
    · intro a b h
      exact congrArg Prod.fst h
  simp [Ax,B,hD]
  omega

include C in
theorem card_section_nonzero (hA : 2 * (aset A).card + 1 = Fintype.card F) {x : F} (hx : x ≠ 0) :
    (sectionSet H A x).card = 2 * Fintype.card F - 1 := by
  by_cases hg : H x
  · rw [card_section_good C hg]
    omega
  · exact card_section_axis hx hg

include C in
theorem blocker_card (hA : 2 * (aset A).card + 1 = Fintype.card F) :
    (blocker H A : Finset (Point F)).card =
      (Fintype.card F - 1) * (2 * Fintype.card F - 1) +
        (Fintype.card F ^ 2 - (aset A).card * (hset H).card) := by
  have he : (blocker H A : Finset (Point F)).card = ∑ x : F, (sectionSet H A x).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset F)) (by simp [Set.MapsTo])]
    apply sum_congr rfl
    intro x _
    refine card_bij' (fun p _ => p.2) (fun p _ => (x,p)) ?_ ?_ ?_ ?_
    · intro p hp
      simp [blocker, sectionSet] at hp ⊢
      simpa [hp.2] using hp.1
    · intro p hp
      simp [blocker, sectionSet] at hp ⊢
      exact hp
    · intro p hp
      simp [blocker] at hp
      exact Prod.ext hp.2.symm rfl
    · simp
  rw [he, ← add_sum_erase _ _ (mem_univ (0 : F)), card_section_zero C]
  have hs : ∑ x ∈ (univ : Finset F).erase 0, (sectionSet H A x).card =
      (Fintype.card F - 1) * (2 * Fintype.card F - 1) := by
    calc
      _ = ∑ _x ∈ (univ : Finset F).erase 0, (2 * Fintype.card F - 1) := by
        apply sum_congr rfl
        intro x hx
        exact card_section_nonzero C hA (mem_erase.mp hx).1
      _ = _ := by simp
  rw [hs, add_comm]


end AffineBlocking.General
