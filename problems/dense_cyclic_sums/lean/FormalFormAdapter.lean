module
public import problems.dense_cyclic_sums.lean.CoreLocalForms
public import problems.dense_cyclic_sums.lean.FormalReplacements

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [DecidableEq G]

def formalHelperLabel {m : ℕ} (a b c t : Fin m → G) (h : FormalHelper m) : G :=
  if h.1=0 then formalLabelX a b t (.inr h.2) else
  if h.1=1 then formalLabelY a b t (.inr h.2) else formalLabelZ a b c (.inr h.2)

def signedHelperPair {m : ℕ} (a b c t : Fin m → G) (h : FormalHelper m) (q : G) : AbsPiece G G :=
  if h.1=0 then yzPair q (-q-formalHelperLabel a b c t h) else
  if h.1=1 then corePair (-q-formalHelperLabel a b c t h) q else
  xyPair q (-q-formalHelperLabel a b c t h)

def activeMode {m : ℕ} : FormalActive m → Fin 4
  | .inl _ => 3
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def activeExternalIndex {m : ℕ} : FormalActive m → Fin m
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr i) => i

theorem formal_active_fiber {m : ℕ} (i : FormalActive m) :
    helperFiber helperActiveOwner i =
      (match i with
       | .inl j => {(0,(j,false)),(1,(finRotate m j,false))}
       | .inr (.inl j) => {(1,(j,true)),(2,(j,true))}
       | .inr (.inr j) => {(0,(j,true)),(2,(j,false))}) := by
  ext h
  rcases h with ⟨k,j,b⟩
  rcases i with i|i
  · fin_cases k <;> cases b <;> simp [helperFiber,helperActiveOwner]
    simpa using (Equiv.symm_apply_eq (finRotate m) (x:=j) (y:=i))
  · rcases i with i|i <;> fin_cases k <;> cases b <;> simp [helperFiber,helperActiveOwner]

theorem formal_base_fiber {m : ℕ} (i : Fin m×Bool) :
    helperFiber (Prod.snd : FormalHelper m → Fin m×Bool) i =
      {(0,i),(1,i),(2,i)} := by
  ext h
  rcases h with ⟨k,j⟩
  fin_cases k <;> simp [helperFiber]

omit [AddCommGroup G] in
@[simp] theorem pieceUnion_single (h : FormalHelper m) (P : FormalHelper m → AbsPiece G G) :
    pieceUnion {h} P=P h := by simp [pieceUnion]

def activeOldParam {m : ℕ} (q : FormalHelper m → G) (k : Fin 3)
    (v : FormalVertex m) : G :=
  match v with
  | .inl _ => 0
  | .inr h => q (k,h)

theorem signed_active_replacement {m : ℕ} (a b c t : Fin m → G)
    (q : FormalHelper m → G) (j : FormalActive m) :
    activeReplacement (fun h => signedHelperPair a b c t h (q h)) j =
      signedOlds (activeMode j)
        (formalLabelX a b t (formalActiveX m j))
        (formalLabelY a b t (formalActiveY m j))
        (formalLabelZ a b c (formalActiveZ m j))
        (activeOldParam q 0 (formalActiveX m j))
        (activeOldParam q 1 (formalActiveY m j))
        (activeOldParam q 2 (formalActiveZ m j)) := by
  unfold activeReplacement fiberPiece
  rw [formal_active_fiber]
  rcases j with j|j
  · simp [pieceUnion_insert, activeMode, activeOldParam, signedOlds, signedOldX, signedOldY,
      signedOldZ, signedHelperPair, formalHelperLabel, formalActiveX, formalActiveY,
      formalLabelX, formalLabelY, formalLabelZ, AbsPiece.cup, AbsPiece.empty,
      yzPair, corePair, xyPair]
  · rcases j with j|j <;>
      simp [pieceUnion_insert, activeMode, activeOldParam, signedOlds, signedOldX, signedOldY,
        signedOldZ, signedHelperPair, formalHelperLabel, formalActiveX, formalActiveY,
        formalActiveZ, formalLabelX, formalLabelY, formalLabelZ, AbsPiece.cup, AbsPiece.empty,
        yzPair, corePair, xyPair]

theorem signed_base_replacement {m : ℕ} (a b c t : Fin m → G)
    (q : FormalHelper m → G) (i : Fin m×Bool) :
    baseReplacement (fun h => signedHelperPair a b c t h (q h)) i =
      signedOlds 0 (formalLabelX a b t (.inr i)) (formalLabelY a b t (.inr i))
        (formalLabelZ a b c (.inr i)) (q (0,i)) (q (1,i)) (q (2,i)) := by
  unfold baseReplacement fiberPiece
  rw [formal_base_fiber]
  simp [pieceUnion_insert,signedOlds,signedOldX,signedOldY,signedOldZ,signedHelperPair,
    formalHelperLabel,AbsPiece.cup,yzPair,corePair,xyPair]

end DenseCyclicSums
