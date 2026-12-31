module
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Pull a finite set back through a permutation without changing its size. -/
def pullPerm (e : G ≃ G) (A : Finset G) : Finset G :=
  A.map e.symm.toEmbedding

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem card_pullPerm (e : G ≃ G) (A : Finset G) :
    (pullPerm e A).card = A.card := Finset.card_map _

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem mem_pullPerm (e : G ≃ G) (A : Finset G) (x : G) :
    x ∈ pullPerm e A ↔ e x ∈ A := by
  unfold pullPerm
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y,hy,hxy⟩
    change e.symm y = x at hxy
    rw [← hxy, Equiv.apply_symm_apply]
    exact hy
  · intro hx
    exact ⟨e x,hx,e.symm_apply_apply x⟩

omit [AddCommGroup G] in
theorem card_inter_lower (A B : Finset G) :
    A.card + B.card ≤ Fintype.card G + (A ∩ B).card := by
  have h := Finset.card_inter_add_card_union A B
  have h' := Finset.card_le_univ (A ∪ B)
  omega

/-- A point can be chosen in the common link after discarding two
explicit finite sets of additional forbidden labels. -/
theorem common_link_three_path (L R Y badU : Finset G) (badV : G → Finset G)
    (r s : G) (hu : Fintype.card G - Y.card + badU.card < L.card)
    (hv : ∀ u, 2 * (Fintype.card G - Y.card) + (badV u).card < R.card) :
    ∃ u v, u ∈ L ∧ v ∈ R ∧ u ∉ badU ∧ v ∉ badV u ∧
      s-u ∈ Y ∧ v-r ∈ Y ∧ v-u ∈ Y := by
  let Au := pullPerm (Equiv.subLeft s) Yᶜ ∪ badU
  have hAu : Au.card ≤ Fintype.card G - Y.card + badU.card := by
    unfold Au
    simpa only [card_pullPerm, Finset.card_compl] using Finset.card_union_le (pullPerm (Equiv.subLeft s) Yᶜ) badU
  obtain ⟨u,huL,huA⟩ := Finset.exists_mem_notMem_of_card_lt_card (hAu.trans_lt hu)
  let Av := (pullPerm (Equiv.subRight r) Yᶜ ∪ pullPerm (Equiv.subRight u) Yᶜ) ∪ badV u
  have hAv : Av.card ≤ 2*(Fintype.card G-Y.card)+(badV u).card := by
    have H := Finset.card_union_le (pullPerm (Equiv.subRight r) Yᶜ)
      (pullPerm (Equiv.subRight u) Yᶜ)
    have H' := Finset.card_union_le
      (pullPerm (Equiv.subRight r) Yᶜ ∪ pullPerm (Equiv.subRight u) Yᶜ) (badV u)
    simp only [card_pullPerm, Finset.card_compl] at H
    unfold Av
    omega
  obtain ⟨v,hvR,hvA⟩ := Finset.exists_mem_notMem_of_card_lt_card (hAv.trans_lt (hv u))
  have hu' : s-u ∈ Y ∧ u ∉ badU := by
    simpa [Au, Finset.mem_union, mem_pullPerm, Finset.mem_compl, Equiv.subLeft_apply] using huA
  have hv' : v-r ∈ Y ∧ v-u ∈ Y ∧ v ∉ badV u := by
    simpa [Av, Finset.mem_union, mem_pullPerm, Finset.mem_compl, Equiv.subRight_apply] using hvA
  exact ⟨u,v,huL,hvR,hu'.2,hv'.2.2,hu'.1,hv'.1,hv'.2.1⟩

/-- Two endpoint sides of the common-link graph in additive notation.
A left point u represents u and u-g; a right point v represents -v and g-v. -/
def commonLeft (X : Finset G) (g : G) : Finset G :=
  X ∩ pullPerm (Equiv.subRight g) X

def commonRight (Z : Finset G) (g : G) : Finset G :=
  pullPerm (Equiv.subLeft (0:G)) Z ∩ pullPerm (Equiv.subLeft g) Z

omit [Fintype G] in
@[simp] theorem mem_commonLeft (X : Finset G) (g u : G) :
    u ∈ commonLeft X g ↔ u ∈ X ∧ u-g ∈ X := by
  simp [commonLeft, Equiv.subRight_apply]

omit [Fintype G] in
@[simp] theorem mem_commonRight (Z : Finset G) (g v : G) :
    v ∈ commonRight Z g ↔ -v ∈ Z ∧ g-v ∈ Z := by
  simp [commonRight, Equiv.subLeft_apply]

theorem commonLeft_card (X : Finset G) (g : G) :
    2*X.card ≤ Fintype.card G + (commonLeft X g).card := by
  have h := card_inter_lower X (pullPerm (Equiv.subRight g) X)
  simp only [card_pullPerm] at h
  unfold commonLeft
  omega

theorem commonRight_card (Z : Finset G) (g : G) :
    2*Z.card ≤ Fintype.card G + (commonRight Z g).card := by
  have h := card_inter_lower (pullPerm (Equiv.subLeft (0:G)) Z) (pullPerm (Equiv.subLeft g) Z)
  simp only [card_pullPerm] at h
  unfold commonRight
  omega

/-- The arithmetic threshold used in the near-full regime. The three
densities are expressed directly as integer inequalities, so no regularity or
rounding assumption is hidden. -/
theorem common_link_from_core (X Y Z badU : Finset G) (badV : G → Finset G)
    (g r s : G)
    (hu : (Fintype.card G - Y.card) + badU.card + Fintype.card G < 2*X.card)
    (hv : ∀ u, 2*(Fintype.card G-Y.card)+(badV u).card+Fintype.card G < 2*Z.card) :
    ∃ u v, u ∈ X ∧ u-g ∈ X ∧ -v ∈ Z ∧ g-v ∈ Z ∧
      u ∉ badU ∧ v ∉ badV u ∧ s-u ∈ Y ∧ v-r ∈ Y ∧ v-u ∈ Y := by
  have hL := commonLeft_card X g
  have hR := commonRight_card Z g
  obtain ⟨u,v,hul,hvr,huA,hvA,h1,h2,h3⟩ :=
    common_link_three_path (commonLeft X g) (commonRight Z g) Y badU badV r s
      (by omega) (fun u => by have H := hv u; omega)
  exact ⟨u,v,(mem_commonLeft X g u).1 hul |>.1,(mem_commonLeft X g u).1 hul |>.2,
    (mem_commonRight Z g v).1 hvr |>.1,(mem_commonRight Z g v).1 hvr |>.2,
    huA,hvA,h1,h2,h3⟩

end DenseCyclicSums
