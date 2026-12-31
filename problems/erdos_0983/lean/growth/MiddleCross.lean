module
public import problems.erdos_0983.lean.growth.MiddleRows
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset

/-- A dense contracted graph admits a bounded selection whose edge surplus
alone pays the full small-prime pool. -/
theorem middle_cross_edges {ι:Type*} [DecidableEq ι] (C:Finset ι) (V:Finset ℕ)
    (g h:ι→ℕ) {B m t D l y R:ℕ}
    (hlabels:∀ e∈C,g e∈V ∧ h e∈V)
    (hV:V.card≤B)
    (hpaths:4*(B+1)<(D/2)^l)
    (hDirect:D*(B+1)+R+(4*l+2)<m)
    (hm:8*m≤t) (hC:t/4≤C.card)
    (hpay:8*(4*l+2)*y≤R) (hy:4*l+2≤y) :
    ∃ C'⊆C,C'.card=R+1 ∧ (edgeVertices C' g h).card+y<C'.card := by
  have hVC : edgeVertices C g h⊆V := by
    intro p hp
    rcases mem_union.mp hp with H|H <;> obtain ⟨e,he,rfl⟩:=mem_image.mp H
    · exact (hlabels e he).1
    · exact (hlabels e he).2
  have hpath : V.card<(D/2)^l := by omega
  have hsize : D*V.card+R+(4*l+2)<C.card := by
    have H := Nat.mul_le_mul_left D (show V.card≤B+1 by omega)
    omega
  obtain ⟨C0,hC0,hC0c,hC0s⟩ := graph_collect_gadgets C g h V hVC hpath hsize hpay hy
  obtain ⟨C',hC'C0,hC'c⟩ := exists_subset_card_eq (show R+1≤C0.card by omega)
  have hc := (card_le_card (show edgeVertices C' g h⊆edgeVertices C0 g h from
    union_subset_union (image_mono g hC'C0) (image_mono h hC'C0))).trans hC0s
  have hR : 2*y≤R := (Nat.mul_le_mul_right y (show 2≤8*(4*l+2) by omega)).trans hpay
  exact ⟨C',hC'C0.trans hC0,hC'c,by omega⟩

theorem middle_cell_budget {n m t:ℕ}
    (h:8*m*(Nat.log 2 n+2)^2*(2*(Nat.log 2 n+2)+1)≤t) :
    8*m≤t ∧ m*(Nat.log 2 n+2)^2*(2*(Nat.log 2 n+2)+1)≤t/8 := by
  have H := Nat.mul_le_mul_left (8*m) (show 1≤(Nat.log 2 n+2)^2 by nlinarith)
  have J := Nat.mul_le_mul_left (8*m*(Nat.log 2 n+2)^2) (show 1≤2*(Nat.log 2 n+2)+1 by omega)
  have hm : 8*m≤t := by simp only [Nat.mul_one] at H J; exact (H.trans J).trans h
  refine ⟨hm,(Nat.le_div_iff_mul_le (by decide : 0<8)).mpr ?_⟩
  calc
    _=8*m*(Nat.log 2 n+2)^2*(2*(Nat.log 2 n+2)+1) := by ring
    _≤_ := h

private theorem middle_prime_card_le (n:ℕ) : n.primesLE.card≤n := by
  calc
    _≤(Icc 1 n).card := card_le_card (fun p hp=>mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩)
    _=_ := by simp

theorem middle_pack_le {n L B:ℕ} (V:Finset ℕ) (hL:4≤L)
    (hpack:V.card*(L/4)≤n.sqrt.primesLE.card)
    (hcut:8*(n.sqrt+1)<B*L) : V.card≤B := by
  have H := Nat.mul_le_mul_left V.card (show L≤8*(L/4) by omega)
  have J := Nat.mul_le_mul_left 8 (hpack.trans (middle_prime_card_le n.sqrt))
  have K : V.card*L≤8*n.sqrt := by
    calc
      _≤V.card*(8*(L/4)) := H
      _=8*(V.card*(L/4)) := by ring
      _≤_ := J
  by_contra! h
  have H' := Nat.mul_le_mul_right L (show B≤V.card by omega)
  omega

theorem middle_cross_for_forest (C V:Finset ℕ) (g h:ℕ→ℕ)
    {n L B m t D l y R:ℕ}
    (hC:t/4≤C.card) (hpack:V.card*(L/4)≤n.sqrt.primesLE.card)
    (hL:4≤L) (hcut:8*(n.sqrt+1)<B*L)
    (hlabels:∀ a∈C,g a∈V ∧ h a∈V)
    (hpaths:4*(B+1)<(D/2)^l)
    (hDirect:D*(B+1)+R+(4*l+2)<m)
    (hm:8*m≤t) (hpay:8*(4*l+2)*y≤R) (hy:4*l+2≤y) :
    ∃ U⊆C,U.card≤2*R+2 ∧ (y.primesLE∪edgeVertices U g h).card<U.card := by
  obtain ⟨U,hUC,hUc,hpay'⟩:=middle_cross_edges C V g h hlabels
    (middle_pack_le V hL hpack hcut) hpaths hDirect hm hC hpay hy
  have H: (y.primesLE∪edgeVertices U g h).card≤y+(edgeVertices U g h).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (middle_prime_card_le y) _)
  exact ⟨U,hUC,by omega,by omega⟩

#print axioms middle_cross_edges
#print axioms middle_cell_budget
#print axioms middle_cross_for_forest
end Erdos983Intermediate.Growth
