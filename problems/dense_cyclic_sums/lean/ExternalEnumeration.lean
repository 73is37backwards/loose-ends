module
public import problems.dense_cyclic_sums.lean.NearFullFinish
public import problems.dense_cyclic_sums.lean.FormalFormAdapter
public import problems.dense_cyclic_sums.lean.LocalFormLift

@[expose] public section
noncomputable section

namespace DenseCyclicSums

open scoped BigOperators

variable {G C A : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C] [DecidableEq A]

def enumFinset (s : Finset A) {m : ℕ} (hm : s.card=m) (i : Fin m) : A :=
  ((Finset.equivFinOfCardEq hm).symm i).val

omit [DecidableEq A] in
theorem enumFinset_mem (s : Finset A) {m : ℕ} (hm : s.card=m) (i : Fin m) :
    enumFinset s hm i∈s := ((Finset.equivFinOfCardEq hm).symm i).property

omit [DecidableEq A] in
theorem enumFinset_injective (s : Finset A) {m : ℕ} (hm : s.card=m) :
    Function.Injective (enumFinset s hm) := by
  intro i j h
  exact (Finset.equivFinOfCardEq hm).symm.injective (Subtype.ext h)

omit [DecidableEq A] in
theorem enumFinset_surjective (s : Finset A) {m : ℕ} (hm : s.card=m) (a : A) (ha : a∈s) :
    ∃ i,enumFinset s hm i=a := by
  refine ⟨Finset.equivFinOfCardEq hm ⟨a,ha⟩,?_⟩
  simp [enumFinset]

omit [DecidableEq G] [DecidableEq A] in
theorem sum_enumFinset (s : Finset A) {m : ℕ} (hm : s.card=m) (f : A → G) :
    (∑ i, f (enumFinset s hm i))=∑ a ∈ s,f a := by
  rw [Finset.sum_subtype s (fun _ => Iff.rfl)]
  exact Equiv.sum_comp (Finset.equivFinOfCardEq hm).symm (fun x => f x.val)

def externalPhysical {m : ℕ} (x : Fin m → C) (y z : Fin m → G)
    (j : FormalActive m) : AbsPiece G C :=
  match j with
  | .inl i => ⟨∅,∅,{z i}⟩
  | .inr (.inl i) => ⟨{x i},∅,∅⟩
  | .inr (.inr i) => ⟨∅,{y i},∅⟩

omit [DecidableEq G] [DecidableEq C] in
theorem externalPhysical_eq {m : ℕ} (x : Fin m → C) (y z : Fin m → G)
    (a b c t : Fin m → G) (j : FormalActive m)
    (hy : ∀ i,b i=y i) (hz : ∀ i,c i= -z i) :
    physicalExternal (activeMode j) (x (activeExternalIndex j))
      (formalLabelY a b t (formalActiveY m j))
      (formalLabelZ a b c (formalActiveZ m j))=externalPhysical x y z j := by
  rcases j with j|j
  · simp [physicalExternal,activeMode,formalActiveZ,formalLabelZ,hz,externalPhysical]
  · rcases j with j|j <;> simp [physicalExternal,activeMode,activeExternalIndex,
      formalActiveY,formalLabelY,hy,externalPhysical]

omit [AddCommGroup G] [DecidableEq G] [DecidableEq C] in
theorem externalPhysical_disj {m : ℕ} (x : Fin m → C) (y z : Fin m → G)
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (i j : FormalActive m) (hne : i≠j) :
    (externalPhysical x y z i).disj (externalPhysical x y z j) := by
  rcases i with i|i <;> rcases j with j|j
  · simpa [externalPhysical,AbsPiece.disj,hz.eq_iff] using hne
  · rcases j with j|j <;> simp [externalPhysical,AbsPiece.disj]
  · rcases i with i|i <;> simp [externalPhysical,AbsPiece.disj]
  · rcases i with i|i <;> rcases j with j|j
    · simpa [externalPhysical,AbsPiece.disj,hx.eq_iff] using hne
    · simp [externalPhysical,AbsPiece.disj]
    · simp [externalPhysical,AbsPiece.disj]
    · simpa [externalPhysical,AbsPiece.disj,hy.eq_iff] using hne

omit [AddCommGroup G] in
theorem externalPhysical_union {m : ℕ} (x : Fin m → C) (y z : Fin m → G) :
    pieceUnion Finset.univ (externalPhysical x y z) =
      ⟨Finset.univ.image x,Finset.univ.image y,Finset.univ.image z⟩ := by
  apply absPiece_ext <;> ext v <;> simp only [pieceUnion,Finset.mem_biUnion,
    Finset.mem_univ,true_and,Finset.mem_image]
  · constructor
    · rintro ⟨j,hj⟩
      rcases j with j|j
      · simp [externalPhysical] at hj
      · rcases j with j|j
        · exact ⟨j,by simpa [externalPhysical,eq_comm] using hj⟩
        · simp [externalPhysical] at hj
    · rintro ⟨i,rfl⟩
      exact ⟨Sum.inr (Sum.inl i),by simp [externalPhysical]⟩
  · constructor
    · rintro ⟨j,hj⟩
      rcases j with j|j
      · simp [externalPhysical] at hj
      · rcases j with j|j
        · simp [externalPhysical] at hj
        · exact ⟨j,by simpa [externalPhysical,eq_comm] using hj⟩
    · rintro ⟨i,rfl⟩
      exact ⟨Sum.inr (Sum.inr i),by simp [externalPhysical]⟩
  · constructor
    · rintro ⟨j,hj⟩
      rcases j with j|j
      · exact ⟨j,by simpa [externalPhysical,eq_comm] using hj⟩
      · rcases j with j|j <;> simp [externalPhysical] at hj
    · rintro ⟨i,rfl⟩
      exact ⟨Sum.inl i,by simp [externalPhysical]⟩

end DenseCyclicSums
