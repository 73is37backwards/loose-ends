module
public import problems.dense_cyclic_sums.lean.ExternalEnumeration
public import problems.dense_cyclic_sums.lean.CoreCandidates
public import problems.dense_cyclic_sums.lean.FormalLiftAdapter

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C]

def actualCoreActiveForm {m : ℕ} (a b c t : Fin (m+1) → G)
    (X Y Z : Finset G)
    (hcharge : ∑ i, (a i+b i+c i)=0)
    (ht : t=formalPotential (fun i => a i+b i+c i))
    (hX : ∀ i,a i∈X) (hY : ∀ i,b i∈Y) (hZ : ∀ i,c i∈Z)
    (j : FormalActive (m+1)) : CoreActiveForm X Y Z where
  mode := activeMode j
  a := formalLabelX a b t (formalActiveX _ j)
  b := formalLabelY a b t (formalActiveY _ j)
  c := formalLabelZ a b c (formalActiveZ _ j)
  charge := by
    subst t
    exact formal_active_valid a b c hcharge j
  hx := by
    rcases j with j|j
    · simp [activeMode]
    · rcases j with j|j
      · simp [activeMode,formalActiveX,formalLabelX,hX]
      · simp [activeMode]
  hy := by
    rcases j with j|j
    · simp [activeMode]
    · rcases j with j|j
      · simp [activeMode]
      · simp [activeMode,formalActiveY,formalLabelY,hY]
  hz := by
    rcases j with j|j
    · simp [activeMode,formalActiveZ,formalLabelZ,hZ]
    · rcases j with j|j <;> simp [activeMode]

/-- Each physical first-stage replacement must itself be one valid signed
core pair, lifted through the fixed designated representatives. -/
def formalPairValid {m : ℕ} (a b c t : Fin m → G)
    (X Y Z : Finset G) (f : G → C) (h : FormalHelper m) (P : AbsPiece G C) : Prop :=
  ∃ q : G, P=liftSignedPiece f (signedHelperPair a b c t h q) ∧
    (signedHelperPair a b c t h q).sub ⟨X,Y,Z⟩

def recoverPairParam {m : ℕ} (a b c t : Fin m → G)
    (X Y Z : Finset G) (f : G → C) (p : FormalHelper m → AbsPiece G C)
    (hp : ∀ h,formalPairValid a b c t X Y Z f h (p h)) (h : FormalHelper m) : G :=
  Classical.choose (hp h)

theorem recoverPairParam_spec {m : ℕ} (a b c t : Fin m → G)
    (X Y Z : Finset G) (f : G → C) (p : FormalHelper m → AbsPiece G C)
    (hp : ∀ h,formalPairValid a b c t X Y Z f h (p h)) (h : FormalHelper m) :
    p h=liftSignedPiece f (signedHelperPair a b c t h (recoverPairParam a b c t X Y Z f p hp h)) ∧
    (signedHelperPair a b c t h (recoverPairParam a b c t X Y Z f p hp h)).sub ⟨X,Y,Z⟩ :=
  Classical.choose_spec (hp h)

/-- Actual valid base form obtained from previously selected physical pairs;
all three pair disjointness fields derive from actual identity disjointness. -/
def actualCoreBaseForm {m : ℕ} (a b c t : Fin m → G)
    (X Y Z : Finset G) (f : G → C) (p : FormalHelper m → AbsPiece G C)
    (hp : ∀ h,formalPairValid a b c t X Y Z f h (p h))
    (hd : ∀ h j,h≠j→(p h).disj (p j))
    (i : Fin m × Bool) : CoreBaseForm X Y Z where
  a := formalLabelX a b t (.inr i)
  b := formalLabelY a b t (.inr i)
  c := formalLabelZ a b c (.inr i)
  u0 := recoverPairParam a b c t X Y Z f p hp (0,i)
  v0 := recoverPairParam a b c t X Y Z f p hp (1,i)
  w0 := recoverPairParam a b c t X Y Z f p hp (2,i)
  charge := formal_base_valid a b c t i
  hx := by
    have H := (recoverPairParam_spec a b c t X Y Z f p hp (0,i)).2
    simpa [signedHelperPair,formalHelperLabel,yzPair,AbsPiece.sub] using H
  hy := by
    have H := (recoverPairParam_spec a b c t X Y Z f p hp (1,i)).2
    simpa [signedHelperPair,formalHelperLabel,corePair,AbsPiece.sub,and_comm] using H
  hz := by
    have H := (recoverPairParam_spec a b c t X Y Z f p hp (2,i)).2
    simpa [signedHelperPair,formalHelperLabel,xyPair,AbsPiece.sub] using H
  dxy := by
    have H := hd (0,i) (1,i) (by simp)
    rw [(recoverPairParam_spec a b c t X Y Z f p hp (0,i)).1,
      (recoverPairParam_spec a b c t X Y Z f p hp (1,i)).1] at H
    simpa [signedHelperPair,formalHelperLabel] using lift_core_disjoint_reverse f _ _ H
  dxz := by
    have H := hd (0,i) (2,i) (by simp)
    rw [(recoverPairParam_spec a b c t X Y Z f p hp (0,i)).1,
      (recoverPairParam_spec a b c t X Y Z f p hp (2,i)).1] at H
    simpa [signedHelperPair,formalHelperLabel] using lift_core_disjoint_reverse f _ _ H
  dyz := by
    have H := hd (1,i) (2,i) (by simp)
    rw [(recoverPairParam_spec a b c t X Y Z f p hp (1,i)).1,
      (recoverPairParam_spec a b c t X Y Z f p hp (2,i)).1] at H
    simpa [signedHelperPair,formalHelperLabel] using lift_core_disjoint_reverse f _ _ H

theorem actualCoreBaseForm_olds {m : ℕ} (a b c t : Fin m → G)
    (X Y Z : Finset G) (f : G → C) (p : FormalHelper m → AbsPiece G C)
    (hp : ∀ h,formalPairValid a b c t X Y Z f h (p h))
    (hd : ∀ h j,h≠j→(p h).disj (p j))
    (i : Fin m × Bool) :
    liftSignedPiece f (actualCoreBaseForm a b c t X Y Z f p hp hd i).olds =
      baseReplacement p i := by
  let q := recoverPairParam a b c t X Y Z f p hp
  have H : p=fun h=>liftSignedPiece f (signedHelperPair a b c t h (q h)) :=
    funext (fun h => (recoverPairParam_spec a b c t X Y Z f p hp h).1)
  conv_rhs => rw [H]
  rw [lift_base_replacement,signed_base_replacement]
  rfl

def activeCandidateParam {m : ℕ} (u v w : G) (h : FormalHelper m) : G :=
  if h.1=0 then u else if h.1=1 then v else w

theorem activeOldParam_candidate {m : ℕ} (a b c t : Fin m → G) (j : FormalActive m) (u v w : G) :
    signedOlds (activeMode j)
      (formalLabelX a b t (formalActiveX m j))
      (formalLabelY a b t (formalActiveY m j))
      (formalLabelZ a b c (formalActiveZ m j))
      (activeOldParam (activeCandidateParam u v w) 0 (formalActiveX m j))
      (activeOldParam (activeCandidateParam u v w) 1 (formalActiveY m j))
      (activeOldParam (activeCandidateParam u v w) 2 (formalActiveZ m j)) =
    signedOlds (activeMode j)
      (formalLabelX a b t (formalActiveX m j))
      (formalLabelY a b t (formalActiveY m j))
      (formalLabelZ a b c (formalActiveZ m j)) u v w := by
  rcases j with j|j
  · simp [activeMode,activeOldParam,activeCandidateParam,formalActiveX,formalActiveY,
      signedOlds,signedOldZ]
  · rcases j with j|j <;>
      simp [activeMode,activeOldParam,activeCandidateParam,formalActiveX,formalActiveY,formalActiveZ,
        signedOlds,signedOldX,signedOldY]

end DenseCyclicSums
