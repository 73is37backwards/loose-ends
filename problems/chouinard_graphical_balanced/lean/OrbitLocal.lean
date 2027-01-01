module
public import problems.chouinard_graphical_balanced.lean.MixedDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

/-- Adjacency in the two-element-set model. -/
def Adj {n : ℕ} (B : Graph n) (v x : Fin n) : Prop :=
  ∃ e ∈ B, e.val = {v,x}

theorem adj_symm {n} {B : Graph n} {v x : Fin n} :
    Adj B v x ↔ Adj B x v := by
  constructor <;> rintro ⟨e,he,h⟩ <;> exact ⟨e,he,h.trans (Finset.pair_comm _ _)⟩

theorem adj_ne {n} {B : Graph n} {v x : Fin n} (h : Adj B v x) : v ≠ x := by
  rintro rfl
  obtain ⟨e,he,h⟩ := h
  have hh := e.property
  simp [h] at hh

theorem adj_of_edge {n} {B : Graph n} (e : Edge n) (he : e ∈ B)
    {v x : Fin n} (h : e.val = {v,x}) : Adj B v x :=
  ⟨e,he,h⟩

theorem pivot {n : ℕ} {B : Graph n} (hB : B.Nonempty) (hproper : B ≠ univ) :
    ∃ v u w : Fin n, Adj B v u ∧ v ≠ w ∧ ¬ Adj B v w := by
  by_contra! h
  obtain ⟨e,he⟩ := hB
  obtain ⟨v,u,hvu,hev⟩ := card_eq_two.mp e.property
  have hfull (x y : Fin n) (hxy : x ≠ y) : Adj B x y := by
    by_cases hxx : x = v
    · subst x
      exact h v u y ⟨e,he,hev⟩ hxy
    · have hax : Adj B v x := h v u x ⟨e,he,hev⟩ (Ne.symm hxx)
      exact h x v y (adj_symm.mp hax) hxy
  apply hproper
  ext f
  simp only [mem_univ, iff_true]
  obtain ⟨x,y,hxy,hf⟩ := card_eq_two.mp f.property
  obtain ⟨g,hg,hg'⟩ := hfull x y hxy
  exact (Subtype.ext (hg'.trans hf.symm) : g = f) ▸ hg

theorem adj_relabel {n} (p : Equiv.Perm (Fin n)) (B : Graph n) (v x : Fin n) :
    Adj (relabel p B) (p v) (p x) ↔ Adj B v x := by
  rw [relabel_eq_map]
  constructor
  · rintro ⟨f,hf,hpair⟩
    obtain ⟨e,he,rfl⟩ := mem_map.mp hf
    refine ⟨e,he,?_⟩
    apply Finset.map_injective p.toEmbedding
    change e.val.map p.toEmbedding = {p v,p x} at hpair
    simpa using hpair
  · rintro ⟨e,he,he'⟩
    refine ⟨edgePerm p e,mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    change e.val.map p.toEmbedding = {p v,p x}
    simp [he']

/-- Pairwise distinguishable relabelings using just transpositions.
Index u stands for the identity; any other neighbor swaps with w, and
any non-neighbor swaps with u. -/
noncomputable def localPerm {α : Type*} [DecidableEq α] (P : α → Prop) (u w x : α) : Equiv.Perm α :=
    if x=u then Equiv.refl α else if P x then Equiv.swap x w else Equiv.swap u x

theorem localPerm_cancel {α : Type*} [DecidableEq α] (P : α → Prop) (u w x z : α) :
    localPerm P u w x (localPerm P u w x z) = z := by
  by_cases hx : x=u <;> by_cases hp : P x <;> simp [localPerm,hx,hp,Equiv.swap_apply_self]

theorem localPerm_fixed {α : Type*} [DecidableEq α] (P : α → Prop) (u w x z : α)
    (hu : z≠u) (hw : z≠w) (hx : z≠x) :
    localPerm P u w x z = z := by
  by_cases he : x=u <;> by_cases hp : P x <;> simp [localPerm,he,hp,Equiv.swap_apply_of_ne_of_ne,hu,hw,hx]

theorem localPerm_distinct {α : Type*} [DecidableEq α] (P : α → Prop)
    {u w : α} (hu : P u) (hw : ¬ P w) {x y : α}
    (eqPred : ∀ z, P (localPerm P u w x z) ↔ P (localPerm P u w y z)) : x=y := by
  by_contra hxy
  have huw : u≠w := fun he => hw (he ▸ hu)
  by_cases hx : x=u
  · subst x
    by_cases hy : P y
    · have hh := eqPred y
      simp [localPerm, Ne.symm hxy,hy,hw] at hh
    · have hh := eqPred u
      simp [localPerm,Ne.symm hxy,hy,hu] at hh
  by_cases hy : y=u
  · subst y
    by_cases hxP : P x
    · have hh := eqPred x
      simp [localPerm,hx,hxP,hw] at hh
    · have hh := eqPred u
      simp [localPerm,hx,hxP,hu] at hh
  by_cases hxP : P x <;> by_cases hyP : P y
  · have hzw : x≠w := fun h=>hw (h ▸ hxP)
    have hh := eqPred x
    simp [localPerm,hx,hy,hxP,hyP,hw,Equiv.swap_apply_def,hxy,hzw] at hh
  · have hh := eqPred u
    simp [localPerm,hx,hy,hxP,hyP,hu,Equiv.swap_apply_def,huw,Ne.symm hx] at hh
  · have hh := eqPred u
    simp [localPerm,hx,hy,hxP,hyP,hu,Equiv.swap_apply_def,huw,Ne.symm hy] at hh
  · have hh := eqPred x
    simp [localPerm,hx,hy,hxP,hyP,hu,Equiv.swap_apply_def,hxy] at hh

end Chouinard
