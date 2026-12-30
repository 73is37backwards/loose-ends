module
public import problems.dense_cyclic_sums.lean.CorePieces

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The non-overlapping helper vertices and the two physical matching
arrangements replacing one formal edge. External and old pieces need not
be label-disjoint: they occur in different alternatives. -/
structure CoreLocalReplacement (X Y Z : Finset G) (F : Finset (CoreEdge G))
    (ban E O : AbsPiece G G) where
  helper : AbsPiece G G
  before : CoreHasPerfect X Y Z F (helper.cup E)
  after : CoreHasPerfect X Y Z F (helper.cup O)
  avoidance : helper.disj ban
  size : PieceSizeLE helper 15
  helperNonempty : helper.x.Nonempty ∧ helper.y.Nonempty ∧ helper.z.Nonempty

/-- All fresh endpoint vertices in the local switch construction. -/
def TripleSelection.fresh {X Y Z BX BY BZ : Finset G} {F : Finset (CoreEdge G)}
    {a b c u0 v0 w0 : G} (s : TripleSelection X Y Z BX BY BZ F a b c u0 v0 w0) :
    AbsPiece G G :=
  ⟨{-s.v-b,s.w,c-s.v+s.w},{s.u,-s.w-c},{-s.u-a,s.v,s.v+b-s.u}⟩

def TripleSelection.mainU {X Y Z BX BY BZ : Finset G} {F : Finset (CoreEdge G)}
    {a b c u0 v0 w0 : G} (s : TripleSelection X Y Z BX BY BZ F a b c u0 v0 w0) :
    AbsPiece G G := corePair (c-s.v+s.w) (s.v+b-s.u)

def TripleSelection.newW {X Y Z BX BY BZ : Finset G} {F : Finset (CoreEdge G)}
    {a b c u0 v0 w0 : G} (s : TripleSelection X Y Z BX BY BZ F a b c u0 v0 w0) :
    AbsPiece G G := corePair s.w (-s.u-a)

def yzPair (y z : G) : AbsPiece G G := ⟨∅,{y},{z}⟩

def xyPair (x y : G) : AbsPiece G G := ⟨{x},{y},∅⟩

def xExternal (a : G) : AbsPiece G G := ⟨{a},∅,∅⟩

section
variable {X Y Z BX BY BZ : Finset G} {F : Finset (CoreEdge G)}
    {a b c u0 v0 w0 : G} (s : TripleSelection X Y Z BX BY BZ F a b c u0 v0 w0)

def TripleSelection.pX : AbsPiece G G := yzPair s.u (-s.u-a)
def TripleSelection.pY : AbsPiece G G := corePair (-s.v-b) s.v
def TripleSelection.pZ : AbsPiece G G := xyPair s.w (-s.w-c)
def TripleSelection.edgeOne : CoreEdge G := (c-s.v+s.w,-s.w-c,s.v)
def TripleSelection.edgeTwo : CoreEdge G := (-s.v-b,s.u,s.v+b-s.u)

omit [Fintype G] in
theorem triple_fresh_eq_before : s.fresh=s.mainU.cup (s.pX.cup (s.pY.cup s.pZ)) := by
  simp only [TripleSelection.fresh,TripleSelection.mainU,TripleSelection.pX,
    TripleSelection.pY,TripleSelection.pZ,corePair,yzPair,xyPair,AbsPiece.cup]
  congr 1 <;> (ext x; simp [or_assoc,or_comm])

omit [Fintype G] in
theorem triple_fresh_eq_after :
    s.fresh=s.newW.cup ((coreSingleton s.edgeOne).cup (coreSingleton s.edgeTwo)) := by
  simp only [TripleSelection.fresh,TripleSelection.newW,TripleSelection.edgeOne,
    TripleSelection.edgeTwo,corePair,coreSingleton,AbsPiece.cup]
  congr 1 <;> (ext x; simp [or_assoc,or_left_comm,or_comm])

omit [Fintype G] in
theorem triple_fresh_disj : s.fresh.disj (⟨BX,BY,BZ⟩ : AbsPiece G G) := by
  simp [TripleSelection.fresh,AbsPiece.disj,Finset.disjoint_left,
    s.forbX1,s.forbX2,s.forbX3,s.forbY1,s.forbY2,s.forbZ1,s.forbZ2,s.forbZ3]

omit [Fintype G] in
theorem triple_fresh_size : PieceSizeLE s.fresh 3 := by
  refine ⟨?_,?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

omit [Fintype G] [DecidableEq G] in
theorem triple_before_disj :
    s.mainU.disj s.pX ∧ s.mainU.disj s.pY ∧ s.mainU.disj s.pZ ∧
    s.pX.disj s.pY ∧ s.pX.disj s.pZ ∧ s.pY.disj s.pZ := by
  simp [AbsPiece.disj,TripleSelection.mainU,TripleSelection.pX,TripleSelection.pY,
    TripleSelection.pZ,corePair,yzPair,xyPair,s.x12,s.y12,s.z12,
    Ne.symm s.x13,Ne.symm s.x23,Ne.symm s.z13,Ne.symm s.z23]

omit [Fintype G] [DecidableEq G] in
theorem triple_after_disj :
    s.newW.disj (coreSingleton s.edgeOne) ∧ s.newW.disj (coreSingleton s.edgeTwo) ∧
    (coreSingleton s.edgeOne).disj (coreSingleton s.edgeTwo) := by
  simp [AbsPiece.disj,TripleSelection.newW,TripleSelection.edgeOne,TripleSelection.edgeTwo,
    corePair,coreSingleton,s.x23,s.z12,s.z13,s.z23,
    Ne.symm s.x12,Ne.symm s.x13,Ne.symm s.y12]

omit [Fintype G] [DecidableEq G] in
theorem triple_edges_valid :
    CoreValid X Y Z F s.edgeOne ∧ CoreValid X Y Z F s.edgeTwo := by
  exact ⟨⟨s.rx,s.wy,s.vu,by change (c-s.v+s.w)+(-s.w-c)+s.v=0; abel,s.edge1⟩,
    ⟨s.vx,s.uy,s.sz,by change (-s.v-b)+s.u+(s.v+b-s.u)=0; abel,s.edge2⟩⟩

omit [Fintype G] [DecidableEq G] in
theorem triple_external_edge_valid (ha : a∈X) :
    CoreValid X Y Z F (a,s.u,-s.u-a) :=
  ⟨ha,s.uy,s.uz,by change a+s.u+(-s.u-a)=0; abel,s.edge3⟩

end

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem AbsPiece.sub_refl (A : AbsPiece G G) : A.sub A :=
  ⟨Finset.Subset.rfl,Finset.Subset.rfl,Finset.Subset.rfl⟩

omit [Fintype G] in
/-- A reusable direct union proof for the local replacement gadget. The
first matching uses U and the three new pairs. The second uses W and the
two ordinary edges, and moves the auxiliary switches to their old pairs. -/
theorem glue_core_local
    {X Y Z : Finset G} {F : Finset (CoreEdge G)} {a b c u0 v0 w0 : G}
    (B E QX QY QZ : AbsPiece G G)
    (s : TripleSelection X Y Z B.x B.y B.z F a b c u0 v0 w0)
    (H0 HX HY HZ : AbsPiece G G)
    (hE : E.sub B) (hQX : QX.sub B) (hQY : QY.sub B) (hQZ : QZ.sub B)
    (hQXY : QX.disj QY) (hQXZ : QX.disj QZ) (hQYZ : QY.disj QZ)
    (h0 : H0.disj (B.cup s.fresh))
    (hx : HX.disj ((B.cup s.fresh).cup H0))
    (hy : HY.disj (((B.cup s.fresh).cup H0).cup HX))
    (hz : HZ.disj ((((B.cup s.fresh).cup H0).cup HX).cup HY))
    (h0s : PieceSizeLE H0 3) (hxs : PieceSizeLE HX 3)
    (hys : PieceSizeLE HY 3) (hzs : PieceSizeLE HZ 3)
    (hb0 : CoreHasPerfect X Y Z F (H0.cup s.mainU))
    (ha0 : CoreHasPerfect X Y Z F (H0.cup s.newW))
    (hbx : CoreHasPerfect X Y Z F (HX.cup (s.pX.cup E)))
    (hax : CoreHasPerfect X Y Z F (HX.cup QX))
    (hby : CoreHasPerfect X Y Z F (HY.cup s.pY))
    (hay : CoreHasPerfect X Y Z F (HY.cup QY))
    (hbz : CoreHasPerfect X Y Z F (HZ.cup s.pZ))
    (haz : CoreHasPerfect X Y Z F (HZ.cup QZ)) :
    Nonempty (CoreLocalReplacement X Y Z F B E (QX.cup (QY.cup QZ))) := by
  let J := s.fresh
  let R := H0.cup (HX.cup (HY.cup (HZ.cup J)))
  have dJB : J.disj B := triple_fresh_disj s
  change H0.disj (B.cup J) at h0
  change HX.disj ((B.cup J).cup H0) at hx
  change HY.disj (((B.cup J).cup H0).cup HX) at hy
  change HZ.disj ((((B.cup J).cup H0).cup HX).cup HY) at hz
  simp only [AbsPiece.disj_cup_right] at h0 hx hy hz
  obtain ⟨h0B,h0J⟩ := h0
  obtain ⟨⟨hxB,hxJ⟩,hx0⟩ := hx
  obtain ⟨⟨⟨hyB,hyJ⟩,hy0⟩,hyx⟩ := hy
  obtain ⟨⟨⟨⟨hzB,hzJ⟩,hz0⟩,hzx⟩,hzy⟩ := hz
  have E_J : J.disj E := AbsPiece.disj_sub_right dJB hE
  have Ju : s.mainU.sub J := by rw [show J=s.mainU.cup (s.pX.cup (s.pY.cup s.pZ)) from triple_fresh_eq_before s]; exact AbsPiece.cup_sub_left _ _
  have Jx : s.pX.sub J := by rw [show J=s.mainU.cup (s.pX.cup (s.pY.cup s.pZ)) from triple_fresh_eq_before s]; exact AbsPiece.sub_trans (AbsPiece.cup_sub_left _ _) (AbsPiece.cup_sub_right _ _)
  have Jy : s.pY.sub J := by rw [show J=s.mainU.cup (s.pX.cup (s.pY.cup s.pZ)) from triple_fresh_eq_before s]; exact AbsPiece.sub_trans (AbsPiece.cup_sub_left _ _) (AbsPiece.sub_trans (AbsPiece.cup_sub_right _ _) (AbsPiece.cup_sub_right _ _))
  have Jz : s.pZ.sub J := by rw [show J=s.mainU.cup (s.pX.cup (s.pY.cup s.pZ)) from triple_fresh_eq_before s]; exact AbsPiece.sub_trans (AbsPiece.cup_sub_right _ _) (AbsPiece.sub_trans (AbsPiece.cup_sub_right _ _) (AbsPiece.cup_sub_right _ _))
  have Jw : s.newW.sub J := by rw [show J=s.newW.cup ((coreSingleton s.edgeOne).cup (coreSingleton s.edgeTwo)) from triple_fresh_eq_after s]; exact AbsPiece.cup_sub_left _ _
  have Je1 : (coreSingleton s.edgeOne).sub J := by rw [show J=s.newW.cup ((coreSingleton s.edgeOne).cup (coreSingleton s.edgeTwo)) from triple_fresh_eq_after s]; exact AbsPiece.sub_trans (AbsPiece.cup_sub_left _ _) (AbsPiece.cup_sub_right _ _)
  have Je2 : (coreSingleton s.edgeTwo).sub J := by rw [show J=s.newW.cup ((coreSingleton s.edgeOne).cup (coreSingleton s.edgeTwo)) from triple_fresh_eq_after s]; exact AbsPiece.sub_trans (AbsPiece.cup_sub_right _ _) (AbsPiece.cup_sub_right _ _)
  obtain ⟨dux,duy,duz,dxy,dxz,dyz⟩ := triple_before_disj s
  obtain ⟨dw1,dw2,d12⟩ := triple_after_disj s
  obtain ⟨he1,he2⟩ := triple_edges_valid s
  have h1 : CoreHasPerfect X Y Z F (coreSingleton s.edgeOne) := ⟨_,core_perfect_singleton he1⟩
  have h2 : CoreHasPerfect X Y Z F (coreSingleton s.edgeTwo) := ⟨_,core_perfect_singleton he2⟩
  have hbefore2 := hby.cup hbz (AbsPiece.disj_cup_left.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hzy),(AbsPiece.disj_sub_right hyJ Jz)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hzJ Jy)),dyz⟩)⟩)
  have hbefore1 := hbx.cup hbefore2 (AbsPiece.disj_cup_left.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hyx),(AbsPiece.disj_sub_right hxJ Jy)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hzx),(AbsPiece.disj_sub_right hxJ Jz)⟩)⟩),(AbsPiece.disj_cup_left.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hyJ Jx)),dxy⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hzJ Jx)),dxz⟩)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hyB hE)),(AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Jy) hE))⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hzB hE)),(AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Jz) hE))⟩)⟩)⟩)⟩)
  have hbefore0 := hb0.cup hbefore1 (AbsPiece.disj_cup_left.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hx0),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_sub_right h0J Jx),(AbsPiece.disj_sub_right h0B hE)⟩)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hy0),(AbsPiece.disj_sub_right h0J Jy)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hz0),(AbsPiece.disj_sub_right h0J Jz)⟩)⟩)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hxJ Ju)),(AbsPiece.disj_cup_right.mpr ⟨dux,(AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Ju) hE)⟩)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hyJ Ju)),duy⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hzJ Ju)),duz⟩)⟩)⟩)⟩)
  have hbefore := hbefore0
  have hafter4 := h1.cup h2 d12
  have hafter3 := haz.cup hafter4 (AbsPiece.disj_cup_left.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_sub_right hzJ Je1),(AbsPiece.disj_sub_right hzJ Je2)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Je1) hQZ)),(AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Je2) hQZ))⟩)⟩)
  have hafter2 := hay.cup hafter3 (AbsPiece.disj_cup_left.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hzy),(AbsPiece.disj_sub_right hyB hQZ)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_sub_right hyJ Je1),(AbsPiece.disj_sub_right hyJ Je2)⟩)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hzB hQY)),hQYZ⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Je1) hQY)),(AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Je2) hQY))⟩)⟩)⟩)
  have hafter1 := hax.cup hafter2 (AbsPiece.disj_cup_left.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hyx),(AbsPiece.disj_sub_right hxB hQY)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hzx),(AbsPiece.disj_sub_right hxB hQZ)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_sub_right hxJ Je1),(AbsPiece.disj_sub_right hxJ Je2)⟩)⟩)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hyB hQX)),hQXY⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hzB hQX)),hQXZ⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Je1) hQX)),(AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Je2) hQX))⟩)⟩)⟩)⟩)
  have hafter0 := ha0.cup hafter1 (AbsPiece.disj_cup_left.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hx0),(AbsPiece.disj_sub_right h0B hQX)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hy0),(AbsPiece.disj_sub_right h0B hQY)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm hz0),(AbsPiece.disj_sub_right h0B hQZ)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_sub_right h0J Je1),(AbsPiece.disj_sub_right h0J Je2)⟩)⟩)⟩)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hxJ Jw)),(AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Jw) hQX)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hyJ Jw)),(AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Jw) hQY)⟩),(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_cup_right.mpr ⟨(AbsPiece.disj_symm (AbsPiece.disj_sub_right hzJ Jw)),(AbsPiece.disj_sub_right (AbsPiece.disj_sub_left dJB Jw) hQZ)⟩),(AbsPiece.disj_cup_right.mpr ⟨dw1,dw2⟩)⟩)⟩)⟩)⟩)
  have hafter := hafter0
  refine ⟨⟨R,?_,?_,?_,?_,?_⟩⟩
  · dsimp [R,J]
    rw [triple_fresh_eq_before s]
    simpa only [AbsPiece.cup_assoc,AbsPiece.cup_comm,AbsPiece.cup_left_comm] using hbefore
  · dsimp [R,J]
    rw [triple_fresh_eq_after s]
    simpa only [AbsPiece.cup_assoc,AbsPiece.cup_comm,AbsPiece.cup_left_comm] using hafter
  · simp [R,h0B,hxB,hyB,hzB,dJB]
  · exact pieceSizeLE_cup h0s (pieceSizeLE_cup hxs (pieceSizeLE_cup hys (pieceSizeLE_cup hzs (triple_fresh_size s))))
  · refine ⟨⟨s.w,?_⟩,⟨s.u,?_⟩,⟨s.v,?_⟩⟩ <;>
      simp [R,J,TripleSelection.fresh,AbsPiece.cup]

end DenseCyclicSums
