module

public import problems.parnas_shraibman_circulant_rank.lean.RankProof

set_option warningAsError true
@[expose] public section

open Matrix

namespace ParnasRank

/-- Boolean rank uses covers by all-one combinatorial rectangles. -/
def RectCover {α : Type*} (M : Matrix α α ℕ) (k : ℕ) : Prop :=
  ∃ R C : Fin k → Set α, ∀ i j, M i j = 1 ↔ ∃ z, i ∈ R z ∧ j ∈ C z

/-- Binary rank uses partitions into all-one combinatorial rectangles. -/
def RectPartition {α : Type*} (M : Matrix α α ℕ) (k : ℕ) : Prop :=
  ∃ R C : Fin k → Set α,
    (∀ i j, M i j = 1 ↔ ∃ z, i ∈ R z ∧ j ∈ C z) ∧
    ∀ i j z w, (i ∈ R z ∧ j ∈ C z) → (i ∈ R w ∧ j ∈ C w) → z=w

/-- An isolation set of ones, with distinct rows and columns. -/
def HasIsolation {α : Type*} (M : Matrix α α ℕ) (k : ℕ) : Prop :=
  ∃ r c : Fin k → α, Function.Injective r ∧ Function.Injective c ∧
    (∀ z, M (r z) (c z) = 1) ∧
    ∀ z w, z ≠ w → ¬ (M (r z) (c w) = 1 ∧ M (r w) (c z) = 1)

def FoolingDiag {α : Type*} (M : Matrix α α ℕ) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, i ≠ j → ¬ (M i j=1 ∧ M j i=1)

theorem blockMat_fooling {h : ℕ} {S : Fin h → Fin h → Bool} (hs : GoodSign S) :
    FoolingDiag (blockMat (F:=ℕ) S) := by
  constructor
  · intro x; simp [blockMat,chosen,hs.1]
  · rintro ⟨i,b⟩ ⟨j,c⟩ hne ⟨hbc,hcb⟩
    simp only [blockMat,chosen,ite_eq_left_iff] at hbc hcb
    by_cases hij : i=j
    · subst j
      have he : c=b := by simpa [blockMat,chosen,hs.1] using hbc
      subst c
      exact hne rfl
    · have hS := hs.2 i j hij
      cases hSi : S i j <;> cases b <;> cases c <;> simp [hSi,hS] at hbc hcb

theorem partition_rows {α : Type*} [Fintype α] (M : Matrix α α ℕ) :
    RectPartition M (Fintype.card α) := by
  classical
  let E := Fintype.equivFin α
  let R (z : Fin (Fintype.card α)) : Set α := {E.symm z}
  let C (z : Fin (Fintype.card α)) : Set α := {j | M (E.symm z) j=1}
  refine ⟨R,C,?_,?_⟩
  · intro i j
    constructor
    · intro hij
      exact ⟨E i,by simp [R],by simpa [C] using hij⟩
    · rintro ⟨z,hr,hc⟩
      have he : i=E.symm z := hr
      simpa [he,C] using hc
  · intro i j z w hz hw
    have hez : i=E.symm z := hz.1
    have hew : i=E.symm w := hw.1
    exact E.symm.injective (hez.symm.trans hew)

theorem cover_of_partition {α : Type*} {M : Matrix α α ℕ} {k : ℕ} (H : RectPartition M k) :
    RectCover M k := by
  obtain ⟨R,C,he,_⟩ := H
  exact ⟨R,C,he⟩

theorem cover_lower {α : Type*} [Fintype α] {M : Matrix α α ℕ} (hf : FoolingDiag M) {k : ℕ}
    (hcover : RectCover M k) : Fintype.card α ≤ k := by
  classical
  obtain ⟨R,C,hRC⟩ := hcover
  choose f hfR hfC using fun i => (hRC i i).mp (hf.1 i)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hne
    have h1 := (hRC i j).mpr ⟨f i,hfR i,he.symm ▸ hfC j⟩
    have h2 := (hRC j i).mpr ⟨f i,he.symm ▸ hfR j,hfC i⟩
    exact hf.2 i j hne ⟨h1,h2⟩
  simpa using Fintype.card_le_of_injective f hi

theorem isolation_exact {α : Type*} [Fintype α] {M : Matrix α α ℕ} (hf : FoolingDiag M) :
    IsGreatest {k : ℕ | HasIsolation M k} (Fintype.card α) := by
  classical
  let E := Fintype.equivFin α
  refine ⟨⟨E.symm,E.symm,E.symm.injective,E.symm.injective,fun z => hf.1 _,fun z w hne =>
    hf.2 _ _ (fun hij => hne (E.symm.injective hij))⟩,?_⟩
  intro k hk
  obtain ⟨r,c,hi,_,_,_⟩ := hk
  simpa using Fintype.card_le_of_injective r hi

theorem rectangle_ranks_exact {α : Type*} [Fintype α] {M : Matrix α α ℕ} (hf : FoolingDiag M) :
    IsLeast {k : ℕ | RectCover M k} (Fintype.card α) ∧
    IsLeast {k : ℕ | RectPartition M k} (Fintype.card α) := by
  refine ⟨⟨cover_of_partition (partition_rows M),fun _ h => cover_lower hf h⟩,
    ⟨partition_rows M,fun _ h => cover_lower hf (cover_of_partition h)⟩⟩

theorem blockMat_other_ranks {h : ℕ} {S : Fin h → Fin h → Bool} (hs : GoodSign S) :
    IsLeast {k : ℕ | RectCover (blockMat (F:=ℕ) S) k} (2*h) ∧
    IsLeast {k : ℕ | RectPartition (blockMat (F:=ℕ) S) k} (2*h) ∧
    IsGreatest {k : ℕ | HasIsolation (blockMat (F:=ℕ) S) k} (2*h) := by
  have hf := blockMat_fooling hs
  have hr := rectangle_ranks_exact hf
  have hi := isolation_exact hf
  have he : Fintype.card (Fin h × Bool) = 2*h := by simp [Nat.mul_comm]
  rw [he] at hr hi
  exact ⟨hr.1,hr.2,hi⟩

end ParnasRank
