module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset Filter Topology
open scoped BigOperators

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- Symmetric set of permitted differences. -/
def symmetricGenerators (H : Finset G) : Finset G := H ∪ H.image Neg.neg

theorem mem_symmetricGenerators {H : Finset G} {x y : G} :
    y-x ∈ symmetricGenerators H ↔ y-x∈H ∨ x-y∈H := by
  unfold symmetricGenerators
  rw [mem_union,mem_image]
  constructor
  · rintro (h|⟨z,hz,he⟩)
    · exact Or.inl h
    · right
      have hh : z=x-y := by rw [← neg_neg z, he]; abel
      rwa [hh] at hz
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨x-y,h,by abel⟩

theorem symmetricGenerators_card (H : Finset G) :
    (symmetricGenerators H).card ≤ 2*H.card := by
  unfold symmetricGenerators
  exact (card_union_le _ _).trans (by have := card_image_le (s:=H) (f:=Neg.neg); omega)

/-- Radius-r ball in the induced directed Cayley graph on S, with permitted
differences L. Symmetrizing L gives the usual undirected ball. -/
def cayleyBall (S L : Finset G) (a : G) : ℕ → Finset G
  | 0 => S.filter (·=a)
  | r+1 => cayleyBall S L a r ∪
      (S.filter fun y => ∃ x ∈ cayleyBall S L a r, y-x∈L)

theorem cayleyBall_subset (S L : Finset G) (a : G) (r : ℕ) :
    cayleyBall S L a r ⊆ S := by
  induction r with
  | zero => exact filter_subset _ _
  | succ r ih =>
    rw [cayleyBall]
    exact union_subset ih (filter_subset _ _)

theorem cayleyBall_step (S L : Finset G) (a : G) (r : ℕ) :
    cayleyBall S L a r ⊆ cayleyBall S L a (r+1) := by
  rw [cayleyBall]
  exact subset_union_left

theorem mem_cayleyBall_self {S L : Finset G} {a : G} (ha : a∈S) (r : ℕ) :
    a∈cayleyBall S L a r := by
  induction r with
  | zero => simp [cayleyBall,ha]
  | succ r ih => exact cayleyBall_step S L a r ih

theorem cayleyBall_adjacent {S L : Finset G} {a x y : G} {r : ℕ}
    (hx : x∈cayleyBall S L a r) (hy : y∈S) (hxy : y-x∈L) :
    y∈cayleyBall S L a (r+1) := by
  rw [cayleyBall,mem_union,mem_filter]
  exact Or.inr ⟨hy,x,hx,hxy⟩

/-- Each ball point has a generator-count representation with each
multiplicity at most the radius. Commutativity is the essential input. -/
theorem cayleyBall_coefficients {S L : Finset G} {a y : G} {r : ℕ}
    (hy : y∈cayleyBall S L a r) :
    ∃ f : (↥L) → Fin (r+1), y=a+∑ h : ↥L,(f h).val • h.val := by
  induction r generalizing y with
  | zero =>
    simp [cayleyBall] at hy
    refine ⟨fun _ => 0,?_⟩
    simp [hy.2]
  | succ r ih =>
    rw [cayleyBall,mem_union,mem_filter] at hy
    rcases hy with hy|⟨_,x,hx,hxy⟩
    · obtain ⟨f,hf⟩ := ih hy
      refine ⟨fun h=>⟨(f h).val,by have := (f h).isLt; omega⟩,?_⟩
      exact hf
    · obtain ⟨f,hf⟩ := ih hx
      let g : ↥L := ⟨y-x,hxy⟩
      let f' : (↥L) → Fin (r+2) :=
        fun h => ⟨(f h).val+(if h=g then 1 else 0),by
          have := (f h).isLt
          split <;> omega⟩
      refine ⟨f',?_⟩
      have hs : (∑ h : ↥L,(f' h).val • h.val) =
          (∑ h : ↥L,(f h).val • h.val)+g.val := by
        change (∑ h : ↥L,((f h).val+(if h=g then 1 else 0)) • h.val)=_
        simp only [add_nsmul,sum_add_distrib,ite_smul,one_nsmul,zero_nsmul]
        rw [sum_ite_eq']
        simp
      rw [hs,← add_assoc,← hf]
      change y=x+(y-x)
      abel

theorem cayleyBall_card (S L : Finset G) (a : G) (r : ℕ) :
    (cayleyBall S L a r).card ≤ (r+1)^L.card := by
  classical
  let f : ((↥L) → Fin (r+1)) → G := fun v=>a+∑ h : ↥L,(v h).val • h.val
  have hsub : cayleyBall S L a r ⊆ Finset.univ.image f := by
    intro y hy
    obtain ⟨v,hv⟩ := cayleyBall_coefficients hy
    exact mem_image.mpr ⟨v,mem_univ _,hv.symm⟩
  apply (card_le_card hsub).trans
  exact card_image_le.trans (by simp)

end DenseCyclicSums
