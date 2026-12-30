module
public import problems.dense_cyclic_sums.lean.FormalSwitchers
public import problems.dense_cyclic_sums.lean.ReplacementGlue

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [DecidableEq G] [DecidableEq C]

/-- A formal helper identity consists of its class and its (index,slot).
No two helpers are identified merely because their group labels coincide. -/
abbrev FormalHelper (m : ℕ) := Fin 3 × (Fin m × Bool)

/-- Its unique occurrence in the activated formal matching. -/
def helperActiveOwner {m : ℕ} (h : FormalHelper m) : FormalActive m :=
  if h.1=0 then
    if h.2.2 then .inr (.inr h.2.1) else .inl h.2.1
  else if h.1=1 then
    if h.2.2 then .inr (.inl h.2.1) else .inl ((finRotate m).symm h.2.1)
  else
    if h.2.2 then .inr (.inl h.2.1) else .inr (.inr h.2.1)

theorem helperActiveOwner_x {m : ℕ} (j : FormalActive m) (h : Fin m×Bool) :
    helperActiveOwner (0,h) = j ↔ formalActiveX m j = Sum.inr h := by
  rcases h with ⟨i,b⟩
  rcases j with j|j
  · cases b <;> simp [helperActiveOwner,formalActiveX,eq_comm]
  · rcases j with j|j <;> cases b <;> simp [helperActiveOwner,formalActiveX,eq_comm]

theorem helperActiveOwner_y {m : ℕ} (j : FormalActive m) (h : Fin m×Bool) :
    helperActiveOwner (1,h) = j ↔ formalActiveY m j = Sum.inr h := by
  rcases h with ⟨i,b⟩
  rcases j with j|j
  · cases b
    · have h10 : (1:Fin 3)≠0 := by decide
      simp only [helperActiveOwner,formalActiveY,Equiv.coe_fn_mk,h10,ite_false,ite_true,
        Bool.false_eq_true,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,and_true]
      exact (Equiv.symm_apply_eq (finRotate m)).trans eq_comm
    · simp [helperActiveOwner,formalActiveY]
  · rcases j with j|j <;> cases b <;> simp [helperActiveOwner,formalActiveY,eq_comm]

theorem helperActiveOwner_z {m : ℕ} (j : FormalActive m) (h : Fin m×Bool) :
    helperActiveOwner (2,h) = j ↔ formalActiveZ m j = Sum.inr h := by
  rcases h with ⟨i,b⟩
  rcases j with j|j
  · cases b <;> simp [helperActiveOwner,formalActiveZ,eq_comm]
  · rcases j with j|j <;> cases b <;> simp [helperActiveOwner,formalActiveZ,eq_comm]

variable {H A : Type*} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]

def helperFiber (owner : H→A) (i : A) : Finset H :=
  Finset.univ.filter (fun h => owner h=i)

def fiberPiece (owner : H→A) (P : H→AbsPiece G C) (i : A) : AbsPiece G C :=
  pieceUnion (helperFiber owner i) P

omit [DecidableEq H] in
theorem fiberPiece_union (owner : H→A) (P : H→AbsPiece G C) :
    pieceUnion Finset.univ (fiberPiece owner P) = pieceUnion Finset.univ P := by
  apply absPiece_ext <;> ext x <;>
    simp [pieceUnion,fiberPiece,helperFiber]

omit [Fintype A] [DecidableEq H] in
theorem fiberPiece_disjoint (owner : H→A) (P : H→AbsPiece G C)
    (hP : ∀ a b, a≠b→(P a).disj (P b)) (i j : A) (hij : i≠j) :
    (fiberPiece owner P i).disj (fiberPiece owner P j) := by
  apply pieceUnion_cross_disjoint
  intro a ha b hb
  apply hP
  intro he
  subst b
  simp [helperFiber] at ha hb
  exact hij (ha.symm.trans hb)

def activeReplacement {m : ℕ} (P : FormalHelper m→AbsPiece G C) (i : FormalActive m) :
    AbsPiece G C := fiberPiece helperActiveOwner P i

def baseReplacement {m : ℕ} (P : FormalHelper m→AbsPiece G C) (i : Fin m×Bool) :
    AbsPiece G C := fiberPiece Prod.snd P i

/-- All replacement pairs of the activated and base formal matchings
partition exactly the same physical set, which is the key hSame input
to absorb_by_replacement_gluing. -/
theorem formal_replacements_same {m : ℕ} (P : FormalHelper m→AbsPiece G C) :
    pieceUnion Finset.univ (activeReplacement P) =
      pieceUnion Finset.univ (baseReplacement P) := by
  unfold activeReplacement baseReplacement
  rw [fiberPiece_union,fiberPiece_union]

theorem formal_replacements_disjoint {m : ℕ} (P : FormalHelper m→AbsPiece G C)
    (hP : ∀ a b, a≠b→(P a).disj (P b)) :
    (∀ i j, i≠j→(activeReplacement P i).disj (activeReplacement P j)) ∧
    (∀ i j, i≠j→(baseReplacement P i).disj (baseReplacement P j)) :=
  ⟨fun i j h => fiberPiece_disjoint helperActiveOwner P hP i j h,
    fun i j h => fiberPiece_disjoint Prod.snd P hP i j h⟩

end DenseCyclicSums
