module
public import problems.dense_cyclic_sums.lean.CoreLocalReplacement

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Mode 0 has no external vertex. Modes 1,2,3 are respectively external
X,Y,Z; the missing partner pair is then the corresponding pair of other
classes. -/
def signedExternal (mode : Fin 4) (a b c : G) : AbsPiece G G :=
  if mode=1 then xExternal a else if mode=2 then ⟨∅,{b},∅⟩ else
    if mode=3 then ⟨∅,∅,{c}⟩ else AbsPiece.empty

def signedOldX (mode : Fin 4) (a u0 : G) : AbsPiece G G :=
  if mode=1 then AbsPiece.empty else yzPair u0 (-u0-a)

def signedOldY (mode : Fin 4) (b v0 : G) : AbsPiece G G :=
  if mode=2 then AbsPiece.empty else corePair (-v0-b) v0

def signedOldZ (mode : Fin 4) (c w0 : G) : AbsPiece G G :=
  if mode=3 then AbsPiece.empty else xyPair w0 (-w0-c)

def signedOlds (mode : Fin 4) (a b c u0 v0 w0 : G) : AbsPiece G G :=
  (signedOldX mode a u0).cup ((signedOldY mode b v0).cup (signedOldZ mode c w0))

def CoreAllLocalRoom (X Y Z : Finset G) (D L : ℕ) : Prop :=
  CoreLocalRoom X Y Z D L ∧ CoreLocalRoom Y Z X D L ∧ CoreLocalRoom Z X Y D L

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem piece_sub_rotate {A B : AbsPiece G G} (h : A.sub B) : (pieceRot A).sub (pieceRot B) :=
  ⟨h.2.1,h.2.2,h.1⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem piece_disj_rotate {A B : AbsPiece G G} (h : A.disj B) : (pieceRot A).disj (pieceRot B) :=
  ⟨h.2.1,h.2.2,h.1⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem pieceRot_empty : pieceRot (AbsPiece.empty : AbsPiece G G)=AbsPiece.empty := rfl

/-- All four modes of an actual local signed-core replacement, with each
auxiliary partner pair present precisely when it is needed. -/
theorem core_local_replacement_any (X Y Z : Finset G) (F : Finset (CoreEdge G))
    (B : AbsPiece G G) (mode : Fin 4) (a b c u0 v0 w0 : G) (D L : ℕ)
    (hzero : a+b+c=0)
    (ha : mode=1→a∈X) (hb : mode=2→b∈Y) (hc : mode=3→c∈Z)
    (holdX : mode≠1 → u0∈Y ∧ -u0-a∈Z)
    (holdY : mode≠2 → v0∈Z ∧ -v0-b∈X)
    (holdZ : mode≠3 → w0∈X ∧ -w0-c∈Y)
    (hE : (signedExternal mode a b c).sub B)
    (hX : (signedOldX mode a u0).sub B)
    (hY : (signedOldY mode b v0).sub B)
    (hZ : (signedOldZ mode c w0).sub B)
    (hXY : (signedOldX mode a u0).disj (signedOldY mode b v0))
    (hXZ : (signedOldX mode a u0).disj (signedOldZ mode c w0))
    (hYZ : (signedOldY mode b v0).disj (signedOldZ mode c w0))
    (hD : CoreDegreeBound F D) (hR : CoreAllLocalRoom X Y Z D L) (hB : PieceSizeLE B L) :
    Nonempty (CoreLocalReplacement X Y Z F B (signedExternal mode a b c)
      (signedOlds mode a b c u0 v0 w0)) := by
  fin_cases mode
  · have V := core_local_replacement_x X Y Z F B false a b c u0 v0 w0 D L hzero
      (by simp) (fun _ => holdX (by decide)) (holdY (by decide)) (holdZ (by decide))
      (by simpa [localExternal,signedExternal] using hE)
      (by simpa [localOldX,signedOldX] using hX) (by simpa [signedOldY] using hY)
      (by simpa [signedOldZ] using hZ) (by simpa [localOldX,signedOldX,signedOldY] using hXY)
      (by simpa [localOldX,signedOldX,signedOldZ] using hXZ)
      (by simpa [signedOldY,signedOldZ] using hYZ) hD hR.1 hB
    simpa [localExternal,localOldX,signedExternal,signedOlds,signedOldX,signedOldY,signedOldZ] using V
  · have V := core_local_replacement_x X Y Z F B true a b c u0 v0 w0 D L hzero
      (fun _ => ha rfl) (by simp) (holdY (by decide)) (holdZ (by decide))
      (by simpa [localExternal,signedExternal] using hE)
      (by simpa [localOldX,signedOldX] using hX) (by simpa [signedOldY] using hY)
      (by simpa [signedOldZ] using hZ) (by simp [localOldX])
      (by simp [localOldX])
      (by simpa [signedOldY,signedOldZ] using hYZ) hD hR.1 hB
    simpa [localExternal,localOldX,signedExternal,signedOlds,signedOldX,signedOldY,signedOldZ] using V
  · have hz : b+c+a=0 := by simpa only [add_comm,add_assoc,add_left_comm] using hzero
    obtain ⟨S⟩ := core_local_replacement_x Y Z X (F.image coreRot) (pieceRot B) true
      b c a v0 w0 u0 D L hz (fun _ => hb rfl) (by simp)
      (holdZ (by decide)) (holdX (by decide))
      (by simpa [localExternal,signedExternal,pieceRot,xExternal] using piece_sub_rotate hE)
      (by simpa [localOldX,signedOldY,pieceRot,AbsPiece.empty] using piece_sub_rotate hY)
      (by simpa [signedOldZ,pieceRot,xyPair,corePair] using piece_sub_rotate hZ)
      (by simpa [signedOldX,pieceRot,yzPair,xyPair] using piece_sub_rotate hX)
      (by simp [localOldX]) (by simp [localOldX])
      (by simpa [signedOldX,signedOldZ,pieceRot,yzPair,xyPair,corePair] using
        piece_disj_rotate (AbsPiece.disj_symm hXZ)) (coreDegreeBound_rotate hD) hR.2.1 (pieceSizeLE_rotate hB)
    have V := S.rotate.rotate
    simp only [coreRot_image_three,pieceRot_three] at V
    refine ⟨?_⟩
    simpa [localExternal,localOldX,signedExternal,signedOlds,signedOldX,signedOldY,signedOldZ,
      pieceRot,xExternal,AbsPiece.cup,AbsPiece.empty,corePair,xyPair,yzPair,Finset.union_comm] using V
  · have hz : c+a+b=0 := by simpa only [add_comm,add_assoc,add_left_comm] using hzero
    obtain ⟨S⟩ := core_local_replacement_x Z X Y ((F.image coreRot).image coreRot)
      (pieceRot (pieceRot B)) true c a b w0 u0 v0 D L hz (fun _ => hc rfl) (by simp)
      (holdX (by decide)) (holdY (by decide))
      (by simpa [localExternal,signedExternal,pieceRot,xExternal] using piece_sub_rotate (piece_sub_rotate hE))
      (by simpa [localOldX,signedOldZ,pieceRot,AbsPiece.empty] using piece_sub_rotate (piece_sub_rotate hZ))
      (by simpa [signedOldX,pieceRot,yzPair,corePair] using piece_sub_rotate (piece_sub_rotate hX))
      (by simpa [signedOldY,pieceRot,corePair,xyPair] using piece_sub_rotate (piece_sub_rotate hY))
      (by simp [localOldX]) (by simp [localOldX])
      (by simpa [signedOldX,signedOldY,pieceRot,yzPair,xyPair,corePair] using piece_disj_rotate (piece_disj_rotate hXY))
      (coreDegreeBound_rotate (coreDegreeBound_rotate hD)) hR.2.2 (pieceSizeLE_rotate (pieceSizeLE_rotate hB))
    have V := S.rotate
    simp only [coreRot_image_three,pieceRot_three] at V
    refine ⟨?_⟩
    simpa [localExternal,localOldX,signedExternal,signedOlds,signedOldX,signedOldY,signedOldZ,
      pieceRot,xExternal,AbsPiece.cup,AbsPiece.empty,corePair,xyPair,yzPair,Finset.union_comm] using V

end DenseCyclicSums
