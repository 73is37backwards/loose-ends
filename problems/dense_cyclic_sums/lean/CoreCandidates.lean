module
public import problems.dense_cyclic_sums.lean.FirstPartnerChoice

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Valid first-phase form: formal labels and the possible external class.
An external occurrence identity is attached through the actual-instance
lift, so equal labels do not identify external clones. -/
structure CoreActiveForm (X Y Z : Finset G) where
  mode : Fin 4
  a : G
  b : G
  c : G
  charge : a+b+c=0
  hx : mode=1→a∈X
  hy : mode=2→b∈Y
  hz : mode=3→c∈Z

def CoreActiveForm.external {X Y Z : Finset G} (A : CoreActiveForm X Y Z) : AbsPiece G G :=
  signedExternal A.mode A.a A.b A.c

/-- Valid second-phase form: all three partner pairs are already prescribed
by their labels and pairwise disjointness. No external vertex is present. -/
structure CoreBaseForm (X Y Z : Finset G) where
  a : G
  b : G
  c : G
  u0 : G
  v0 : G
  w0 : G
  charge : a+b+c=0
  hx : u0∈Y ∧ -u0-a∈Z
  hy : v0∈Z ∧ -v0-b∈X
  hz : w0∈X ∧ -w0-c∈Y
  dxy : (yzPair u0 (-u0-a)).disj (corePair (-v0-b) v0)
  dxz : (yzPair u0 (-u0-a)).disj (xyPair w0 (-w0-c))
  dyz : (corePair (-v0-b) v0).disj (xyPair w0 (-w0-c))

def CoreBaseForm.olds {X Y Z : Finset G} (A : CoreBaseForm X Y Z) : AbsPiece G G :=
  signedOlds 0 A.a A.b A.c A.u0 A.v0 A.w0

/-- The concrete active-edge gadget. Its occupied piece contains its
chosen partner pairs; the alternative uses the same helper and the
possible external vertex instead. -/
structure CoreActiveCandidate {X Y Z : Finset G} (F : Finset (CoreEdge G)) (A : CoreActiveForm X Y Z) where
  u0 : G
  v0 : G
  w0 : G
  helper : AbsPiece G G
  hx : u0∈Y ∧ -u0-A.a∈Z
  hy : v0∈Z ∧ -v0-A.b∈X
  hz : w0∈X ∧ -w0-A.c∈Y
  dxy : (signedOldX A.mode A.a u0).disj (signedOldY A.mode A.b v0)
  dxz : (signedOldX A.mode A.a u0).disj (signedOldZ A.mode A.c w0)
  dyz : (signedOldY A.mode A.b v0).disj (signedOldZ A.mode A.c w0)
  disjOlds : helper.disj (signedOlds A.mode A.a A.b A.c u0 v0 w0)
  disjExternal : (helper.cup (signedOlds A.mode A.a A.b A.c u0 v0 w0)).disj A.external
  perfect : CoreHasPerfect X Y Z F (helper.cup (signedOlds A.mode A.a A.b A.c u0 v0 w0))
  alternate : CoreHasPerfect X Y Z F (helper.cup A.external)
  helperNonempty : helper.x.Nonempty
  helperSize : PieceSizeLE helper 15

def CoreActiveCandidate.olds {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {A : CoreActiveForm X Y Z} (C : CoreActiveCandidate F A) : AbsPiece G G :=
  signedOlds A.mode A.a A.b A.c C.u0 C.v0 C.w0

def CoreActiveCandidate.occupied {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {A : CoreActiveForm X Y Z} (C : CoreActiveCandidate F A) : AbsPiece G G :=
  C.helper.cup C.olds

omit [Fintype G] in
theorem CoreActiveCandidate.occupied_size {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {A : CoreActiveForm X Y Z} (C : CoreActiveCandidate F A) : PieceSizeLE C.occupied 18 :=
  pieceSizeLE_cup C.helperSize (signedOlds_size _ _ _ _ _ _ _)

omit [Fintype G] in
theorem CoreActiveCandidate.occupied_nonempty {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {A : CoreActiveForm X Y Z} (C : CoreActiveCandidate F A) : C.occupied.x.Nonempty :=
  C.helperNonempty.mono (Finset.subset_union_left)

structure CoreBaseCandidate {X Y Z : Finset G} (F : Finset (CoreEdge G)) (A : CoreBaseForm X Y Z) where
  helper : AbsPiece G G
  disjOlds : helper.disj A.olds
  perfect : CoreHasPerfect X Y Z F helper
  alternate : CoreHasPerfect X Y Z F (helper.cup A.olds)
  helperNonempty : helper.x.Nonempty
  helperSize : PieceSizeLE helper 15

omit [AddCommGroup G] [DecidableEq G] in
theorem nearfull_core_all_local_room {ε : ℝ} {X Y Z : Finset G} {D L : ℕ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z) (hD : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hL : (L:ℝ)+12≤ε*(Fintype.card G:ℝ)/100) : CoreAllLocalRoom X Y Z D L :=
  ⟨nearfull_core_local_room hε hεsmall hn h hD hL,
   nearfull_core_local_room hε hεsmall hn (nearfullCoreCards_rotate h) hD hL,
   nearfull_core_local_room hε hεsmall hn (nearfullCoreCards_rotate (nearfullCoreCards_rotate h)) hD hL⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem AbsPiece.sub_empty (B : AbsPiece G G) : (AbsPiece.empty : AbsPiece G G).sub B := by
  simp [AbsPiece.sub,AbsPiece.empty]

omit [AddCommGroup G] [Fintype G] in
theorem old_left_sub (A B C : AbsPiece G G) : A.sub (A.cup (B.cup C)) := AbsPiece.cup_sub_left _ _
omit [AddCommGroup G] [Fintype G] in
theorem old_mid_sub (A B C : AbsPiece G G) : B.sub (A.cup (B.cup C)) :=
  AbsPiece.sub_trans (AbsPiece.cup_sub_left _ _) (AbsPiece.cup_sub_right _ _)
omit [AddCommGroup G] [Fintype G] in
theorem old_right_sub (A B C : AbsPiece G G) : C.sub (A.cup (B.cup C)) :=
  AbsPiece.sub_trans (AbsPiece.cup_sub_right _ _) (AbsPiece.cup_sub_right _ _)

/-- Active local forms can be realized avoiding any sufficiently small
physical label budget, choosing fresh partner pairs at the same time. -/
theorem active_candidate_available {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    (A : CoreActiveForm X Y Z) (B : AbsPiece G G) (D L : ℕ) {ε : ℝ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z)
    (hD : CoreDegreeBound F D) (hDsmall : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hB : PieceSizeLE B L) (hL : (L:ℝ)+16≤ε*(Fintype.card G:ℝ)/100) :
    ∃ C : CoreActiveCandidate F A, C.occupied.disj B := by
  let E := A.external
  let B0 := B.cup E
  have B0size : PieceSizeLE B0 (L+1) := pieceSizeLE_cup hB (signedExternal_size _ _ _ _)
  obtain ⟨hXY,hXZ,hYZ⟩ := nearfull_pair_room hε hεsmall hn h (L:=L+1) (by push_cast; linarith)
  obtain ⟨P⟩ := first_partner_choice X Y Z B0 A.a A.b A.c (L+1) B0size hXY hXZ hYZ
  let QX := signedOldX A.mode A.a P.u0
  let QY := signedOldY A.mode A.b P.v0
  let QZ := signedOldZ A.mode A.c P.w0
  let O := QX.cup (QY.cup QZ)
  obtain ⟨dX,dY,dZ,dxy,dxz,dyz⟩ := P.old_disj A.mode
  have dO : O.disj B0 := by
    exact AbsPiece.disj_cup_left.mpr ⟨dX,AbsPiece.disj_cup_left.mpr ⟨dY,dZ⟩⟩
  let B1 := B0.cup O
  have B1size : PieceSizeLE B1 (L+4) := by
    simpa [B1,O,QX,QY,QZ,signedOlds,Nat.add_assoc] using
      pieceSizeLE_cup B0size (signedOlds_size A.mode A.a A.b A.c P.u0 P.v0 P.w0)
  have room := nearfull_core_all_local_room hε hεsmall hn h hDsmall (L:=L+4) (by push_cast; linarith)
  obtain ⟨S⟩ := core_local_replacement_any X Y Z F B1 A.mode A.a A.b A.c P.u0 P.v0 P.w0 D (L+4)
    A.charge A.hx A.hy A.hz (fun _=>P.ux) (fun _=>P.vy) (fun _=>P.wz)
    (AbsPiece.sub_trans (AbsPiece.cup_sub_right B E) (AbsPiece.cup_sub_left B0 O))
    (AbsPiece.sub_trans (old_left_sub QX QY QZ) (AbsPiece.cup_sub_right B0 O))
    (AbsPiece.sub_trans (old_mid_sub QX QY QZ) (AbsPiece.cup_sub_right B0 O))
    (AbsPiece.sub_trans (old_right_sub QX QY QZ) (AbsPiece.cup_sub_right B0 O))
    dxy dxz dyz hD room B1size
  have dSO : S.helper.disj O := AbsPiece.disj_sub_right S.avoidance (AbsPiece.cup_sub_right B0 O)
  have dOE : O.disj E := AbsPiece.disj_sub_right dO (AbsPiece.cup_sub_right B E)
  have dSE : S.helper.disj E := AbsPiece.disj_sub_right S.avoidance
    (AbsPiece.sub_trans (AbsPiece.cup_sub_right B E) (AbsPiece.cup_sub_left B0 O))
  refine ⟨⟨P.u0,P.v0,P.w0,S.helper,P.ux,P.vy,P.wz,dxy,dxz,dyz,dSO,
    AbsPiece.disj_cup_left.mpr ⟨dSE,dOE⟩,S.after,S.before,S.helperNonempty.1,S.size⟩,?_⟩
  change (S.helper.cup O).disj B
  exact AbsPiece.disj_cup_left.mpr ⟨AbsPiece.disj_sub_right S.avoidance
    (AbsPiece.sub_trans (AbsPiece.cup_sub_left B E) (AbsPiece.cup_sub_left B0 O)),
    AbsPiece.disj_sub_right dO (AbsPiece.cup_sub_left B E)⟩

/-- Base forms retain the prescribed partner pairs and choose only the
disjoint core helper, avoiding every prescribed and banned vertex. -/
theorem base_candidate_available {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    (A : CoreBaseForm X Y Z) (B : AbsPiece G G) (D L : ℕ) {ε : ℝ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z)
    (hD : CoreDegreeBound F D) (hDsmall : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hB : PieceSizeLE B L) (hL : (L:ℝ)+15≤ε*(Fintype.card G:ℝ)/100) :
    ∃ C : CoreBaseCandidate F A, C.helper.disj B := by
  let O := A.olds
  let B1 := B.cup O
  have B1size : PieceSizeLE B1 (L+3) := pieceSizeLE_cup hB (signedOlds_size 0 _ _ _ _ _ _)
  have room := nearfull_core_all_local_room hε hεsmall hn h hDsmall (L:=L+3) (by push_cast; linarith)
  obtain ⟨S⟩ := core_local_replacement_any X Y Z F B1 0 A.a A.b A.c A.u0 A.v0 A.w0 D (L+3)
    A.charge (by simp) (by simp) (by simp)
    (fun _=>A.hx) (fun _=>A.hy) (fun _=>A.hz)
    (by simpa [signedExternal] using (AbsPiece.sub_empty B1))
    (AbsPiece.sub_trans (old_left_sub _ _ _) (AbsPiece.cup_sub_right B O))
    (AbsPiece.sub_trans (old_mid_sub _ _ _) (AbsPiece.cup_sub_right B O))
    (AbsPiece.sub_trans (old_right_sub _ _ _) (AbsPiece.cup_sub_right B O))
    (by simpa [signedOldX,signedOldY] using A.dxy)
    (by simpa [signedOldX,signedOldZ] using A.dxz)
    (by simpa [signedOldY,signedOldZ] using A.dyz) hD room B1size
  have hp : CoreHasPerfect X Y Z F S.helper := by simpa [signedExternal] using S.before
  exact ⟨⟨S.helper,AbsPiece.disj_sub_right S.avoidance (AbsPiece.cup_sub_right B O),hp,
    S.after,S.helperNonempty.1,S.size⟩,AbsPiece.disj_sub_right S.avoidance (AbsPiece.cup_sub_left B O)⟩

end DenseCyclicSums
