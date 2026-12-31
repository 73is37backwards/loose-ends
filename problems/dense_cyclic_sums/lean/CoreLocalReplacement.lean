module
public import problems.dense_cyclic_sums.lean.CoreAuxSwitch

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Numerical resources for a local edge replacement at a core of the
three signed label sets, with at most L initially forbidden labels per class. -/
def CoreLocalRoom (X Y Z : Finset G) (D L : ℕ) : Prop :=
  Fintype.card G+2*L+2<X.card+Z.card ∧
  2*Fintype.card G+3*L+3+D<2*X.card+Y.card ∧
  2*Fintype.card G+3*L+4+2*D<Y.card+2*Z.card ∧
  CoreAllLinkRoom X Y Z D (L+12)

def localExternal (ext : Bool) (a : G) : AbsPiece G G :=
  if ext then xExternal a else AbsPiece.empty

def localOldX (ext : Bool) (a u0 : G) : AbsPiece G G :=
  if ext then AbsPiece.empty else yzPair u0 (-u0-a)

/-- At most one external vertex is in the X class; otherwise this local
factor is the ordinary Y,Z auxiliary partner-pair switch. -/
theorem local_x_factor {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {B : AbsPiece G G} {a b c u0 v0 w0 : G}
    (s : TripleSelection X Y Z B.x B.y B.z F a b c u0 v0 w0)
    (ban : AbsPiece G G) (ext : Bool) (D L : ℕ)
    (ha : ext=true → a∈X) (hold : ext=false → u0∈Y ∧ -u0-a∈Z)
    (hD : CoreDegreeBound F D) (hR : CoreAllLinkRoom X Y Z D L)
    (hB : PieceSizeLE ban L) :
    ∃ HX : AbsPiece G G, HX.disj ban ∧ PieceSizeLE HX 3 ∧
      CoreHasPerfect X Y Z F (HX.cup (s.pX.cup (localExternal ext a))) ∧
      CoreHasPerfect X Y Z F (HX.cup (localOldX ext a u0)) := by
  cases ext
  · obtain ⟨hu0,hz0⟩ := hold rfl
    obtain ⟨S⟩ := core_yz_aux_switch X Y Z ban F a u0 s.u D L s.u_ne hu0 s.uy hz0 s.uz hD hR hB
    refine ⟨S.helper,S.avoidance,S.helper_size,?_,?_⟩
    · simpa [localExternal,TripleSelection.pX] using
        (show CoreHasPerfect X Y Z F (S.helper.cup (yzPair s.u (-s.u-a))) from ⟨S.after,S.afterPerfect⟩)
    · simpa [localOldX] using (show CoreHasPerfect X Y Z F (S.helper.cup (yzPair u0 (-u0-a))) from ⟨S.before,S.beforePerfect⟩)
  · refine ⟨AbsPiece.empty,by simp,by simp [PieceSizeLE,AbsPiece.empty],?_,?_⟩
    · have h := core_perfect_singleton (triple_external_edge_valid s (ha rfl))
      have hEq : s.pX.cup (xExternal a) = coreSingleton (a,s.u,-s.u-a) := by
        simp [TripleSelection.pX,yzPair,xExternal,AbsPiece.cup,coreSingleton]
      simpa [localExternal, hEq] using
        (show CoreHasPerfect X Y Z F (coreSingleton (a,s.u,-s.u-a)) from ⟨_,h⟩)
    · simpa [localOldX] using core_has_empty X Y Z F

/-- Literal signed-core replacement: all helper vertices are clean, there
are at most fifteen in each class, and both matching alternatives consist
of valid signed edges, avoiding the prescribed forbidden-edge set. -/
theorem core_local_replacement_x (X Y Z : Finset G) (F : Finset (CoreEdge G))
    (B : AbsPiece G G) (ext : Bool) (a b c u0 v0 w0 : G) (D L : ℕ)
    (hzero : a+b+c=0) (ha : ext=true → a∈X)
    (holdX : ext=false → u0∈Y ∧ -u0-a∈Z)
    (holdY : v0∈Z ∧ -v0-b∈X) (holdZ : w0∈X ∧ -w0-c∈Y)
    (hE : (localExternal ext a).sub B)
    (hX : (localOldX ext a u0).sub B)
    (hY : (corePair (-v0-b) v0).sub B) (hZ : (xyPair w0 (-w0-c)).sub B)
    (hXY : (localOldX ext a u0).disj (corePair (-v0-b) v0))
    (hXZ : (localOldX ext a u0).disj (xyPair w0 (-w0-c)))
    (hYZ : (corePair (-v0-b) v0).disj (xyPair w0 (-w0-c)))
    (hD : CoreDegreeBound F D) (hR : CoreLocalRoom X Y Z D L) (hB : PieceSizeLE B L) :
    Nonempty (CoreLocalReplacement X Y Z F B (localExternal ext a)
      ((localOldX ext a u0).cup ((corePair (-v0-b) v0).cup (xyPair w0 (-w0-c))))) := by
  obtain ⟨hv,hw,hu,hL⟩ := hR
  obtain ⟨s⟩ := choose_triple_selection X Y Z B.x B.y B.z F a b c u0 v0 w0 D hzero hD.1 hD.2.2
    (by obtain ⟨hx,hy,hz⟩ := hB; omega)
    (by obtain ⟨hx,hy,hz⟩ := hB; omega)
    (by obtain ⟨hx,hy,hz⟩ := hB; omega)
  let B0 := B.cup s.fresh
  have B0size : PieceSizeLE B0 (L+3) := pieceSizeLE_cup hB (triple_fresh_size s)
  let g := c-s.v
  let r := c-s.v+s.w
  let t := -(s.v+b-s.u)
  have hg : g≠0 := sub_ne_zero.mpr s.v_ne.symm
  have hrw : r-g=s.w := by dsimp [r,g]; abel
  have htz : g-t= -s.u-a := by
    dsimp [g,t]
    calc c-s.v-(-(s.v+b-s.u)) = (a+b+c)+(-s.u-a) := by abel
      _ = -s.u-a := by rw [hzero,zero_add]
  obtain ⟨S0⟩ := core_link_switch_room X Y Z B0 F g r t D (L+12) hg s.rx
    (by rw [hrw]; exact s.wx) (by simpa [t] using s.sz) (by rw [htz]; exact s.uz)
    hD hL.1 (B0size.mono (by omega))
  let H0 := S0.helper
  have hb0 : CoreHasPerfect X Y Z F (H0.cup s.mainU) := by
    exact ⟨S0.before,by simpa [H0,TripleSelection.mainU,r,t] using S0.beforePerfect⟩
  have ha0 : CoreHasPerfect X Y Z F (H0.cup s.newW) := by
    exact ⟨S0.after,by simpa [H0,TripleSelection.newW,hrw,htz] using S0.afterPerfect⟩
  let B1 := B0.cup H0
  have B1size : PieceSizeLE B1 (L+6) := by simpa [B1,H0,Nat.add_assoc] using pieceSizeLE_cup B0size S0.helper_size
  obtain ⟨HX,hx,hxs,hbx,hax⟩ := local_x_factor s B1 ext D (L+12) ha holdX hD hL (B1size.mono (by omega))
  let B2 := B1.cup HX
  have B2size : PieceSizeLE B2 (L+9) := by simpa [B2,Nat.add_assoc] using pieceSizeLE_cup B1size hxs
  obtain ⟨SY⟩ := core_xz_aux_switch X Y Z B2 F b v0 s.v D (L+12) s.vv_ne
    holdY.1 s.vu holdY.2 s.vx hD hL (B2size.mono (by omega))
  let HY := SY.helper
  let B3 := B2.cup HY
  have B3size : PieceSizeLE B3 (L+12) := by simpa [B3,HY,Nat.add_assoc] using pieceSizeLE_cup B2size SY.helper_size
  obtain ⟨SZ⟩ := core_xy_aux_switch X Y Z B3 F c w0 s.w D (L+12) s.w_ne
    holdZ.1 s.wx holdZ.2 s.wy hD hL B3size
  exact glue_core_local B (localExternal ext a) (localOldX ext a u0)
    (corePair (-v0-b) v0) (xyPair w0 (-w0-c)) s H0 HX HY SZ.helper
    hE hX hY hZ hXY hXZ hYZ S0.avoidance hx SY.avoidance SZ.avoidance
    S0.helper_size hxs SY.helper_size SZ.helper_size hb0 ha0 hbx hax
    ⟨SY.after,SY.afterPerfect⟩ ⟨SY.before,SY.beforePerfect⟩
    ⟨SZ.after,SZ.afterPerfect⟩ ⟨SZ.before,SZ.beforePerfect⟩

omit [Fintype G] in
theorem coreHasPerfect_rotate {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {P : AbsPiece G G} (h : CoreHasPerfect X Y Z F P) :
    CoreHasPerfect Y Z X (F.image coreRot) (pieceRot P) := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M.image coreRot,corePerfect_rotate hM⟩

omit [Fintype G] in
def CoreLocalReplacement.rotate {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {B E O : AbsPiece G G} (S : CoreLocalReplacement X Y Z F B E O) :
    CoreLocalReplacement Y Z X (F.image coreRot) (pieceRot B) (pieceRot E) (pieceRot O) where
  helper := pieceRot S.helper
  before := by simpa using coreHasPerfect_rotate S.before
  after := by simpa using coreHasPerfect_rotate S.after
  avoidance := ⟨S.avoidance.2.1,S.avoidance.2.2,S.avoidance.1⟩
  size := pieceSizeLE_rotate S.size
  helperNonempty := ⟨S.helperNonempty.2.1,S.helperNonempty.2.2,S.helperNonempty.1⟩

end DenseCyclicSums
