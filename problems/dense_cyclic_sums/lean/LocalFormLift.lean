module
public import problems.dense_cyclic_sums.lean.LocalLiftGlue
public import problems.dense_cyclic_sums.lean.CoreLocalForms

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C]

/-- Every physical external singleton is exactly the signed source
singleton under the ordinary representative map, except the X singleton
where its actual clone occurrence can be prescribed separately. -/
def physicalExternal (mode : Fin 4) (x : C) (b c : G) : AbsPiece G C :=
  if mode=1 then ⟨{x},∅,∅⟩ else if mode=2 then ⟨∅,{b},∅⟩ else
    if mode=3 then ⟨∅,∅,{-c}⟩ else AbsPiece.empty

def localRepresentative (mode : Fin 4) (f : G → C) (a : G) (x : C) : G → C :=
  if mode=1 then overrideRepresentative f a x else f

omit [AddCommGroup G] [DecidableEq C] in
theorem localRepresentative_valid (I : DenseInstance G C)
    (mode : Fin 4) (f : G → C) (a : G) (x : C) (X : Finset G)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hx : mode=1 → x∈I.X ∧ I.label x=a) :
    ∀ z ∈ X,localRepresentative mode f a x z∈I.X ∧
      I.label (localRepresentative mode f a x z)=z := by
  intro z hz
  by_cases hm : mode=1
  · simp only [localRepresentative,ite_eq_left hm]
    exact overrideRepresentative_spec I f a x (hx hm) z (Or.inr (hf z hz))
  · simpa [localRepresentative,hm] using hf z hz

theorem localRepresentative_piece (mode : Fin 4) (f : G → C) (a : G) (x : C)
    (P : AbsPiece G G) (h : mode=1 → a∉P.x) :
    liftSignedPiece (localRepresentative mode f a x) P=liftSignedPiece f P := by
  by_cases hm : mode=1
  · simp only [localRepresentative,ite_eq_left hm]
    exact liftSignedPiece_override f a x P (h hm)
  · simp [localRepresentative,hm]

theorem localRepresentative_external (mode : Fin 4) (f : G → C) (a b c : G) (x : C) :
    liftSignedPiece (localRepresentative mode f a x) (signedExternal mode a b c)=
      physicalExternal mode x b c := by
  fin_cases mode <;> simp [localRepresentative,signedExternal,physicalExternal,
    AbsPiece.empty,xExternal,liftSignedPiece,overrideRepresentative]

theorem lift_local_form (I : DenseInstance G C)
    (X Y Z : Finset G) (F : Finset (CoreEdge G)) (B : AbsPiece G G)
    (mode : Fin 4) (a b c u v w : G) (x : C)
    (L : CoreLocalReplacement X Y Z F B (signedExternal mode a b c)
      (signedOlds mode a b c u v w))
    (f : G → C)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hx : mode=1 → x∈I.X ∧ I.label x=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    (hE : (signedExternal mode a b c).sub B) :
    (∃ M, PerfectOn I ((liftSignedPiece f L.helper).cup
      (physicalExternal mode x b c)) M) ∧
    (∃ M, PerfectOn I ((liftSignedPiece f L.helper).cup
      (liftSignedPiece f (signedOlds mode a b c u v w))) M) := by
  have H := lift_local_replacement I X Y Z F B _ _ L f
    (localRepresentative mode f a x) hf (localRepresentative_valid I mode f a x X hf hx)
    hy hz (localRepresentative_piece mode f a x L.helper (by
      intro hm ha
      apply Finset.disjoint_left.mp L.avoidance.1 ha
      apply hE.1
      simp [signedExternal,hm,xExternal]))
  rwa [localRepresentative_external] at H

end DenseCyclicSums
