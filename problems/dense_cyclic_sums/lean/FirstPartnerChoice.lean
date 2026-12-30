module
public import problems.dense_cyclic_sums.lean.CoreLocalForms
public import problems.dense_cyclic_sums.lean.CoreLocalRoomBudget

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Every prescribed partner charge has many possible complementary pairs
in two >half-dense core classes, even after explicit vertex deletions. -/
theorem choose_complementary_pair (A B BA BB : Finset G) (a : G)
    (h : Fintype.card G+BA.card+BB.card<A.card+B.card) :
    ∃ u∈A, -u-a∈B ∧ u∉BA ∧ -u-a∉BB := by
  let V := A∩pullPerm (Equiv.subLeft (-a)) B
  let W := BA∪pullPerm (Equiv.subLeft (-a)) BB
  have hV : A.card+B.card≤Fintype.card G+V.card := by
    simpa [V] using card_inter_lower A (pullPerm (Equiv.subLeft (-a)) B)
  have hW : W.card≤BA.card+BB.card := by
    simpa [W] using Finset.card_union_le BA (pullPerm (Equiv.subLeft (-a)) BB)
  obtain ⟨u,hu,hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card (show W.card<V.card by omega)
  simp [V,Equiv.subLeft_apply] at hu
  simp [W,Equiv.subLeft_apply,not_or] at hu'
  refine ⟨u,hu.1,?_,hu'.1,?_⟩
  · rw [show -u-a= -a-u by abel]; exact hu.2
  · rw [show -u-a= -a-u by abel]; exact hu'.2

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem pair_size_yz (y z : G) : PieceSizeLE (yzPair y z) 1 := by simp [PieceSizeLE,yzPair]
omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem pair_size_xz (x z : G) : PieceSizeLE (corePair x z) 1 := by simp [PieceSizeLE,corePair]
omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem pair_size_xy (x y : G) : PieceSizeLE (xyPair x y) 1 := by simp [PieceSizeLE,xyPair]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem signedExternal_size (mode : Fin 4) (a b c : G) : PieceSizeLE (signedExternal mode a b c) 1 := by
  fin_cases mode <;> simp [signedExternal,xExternal,AbsPiece.empty,PieceSizeLE]

omit [Fintype G] in
theorem signedOlds_size (mode : Fin 4) (a b c u0 v0 w0 : G) :
    PieceSizeLE (signedOlds mode a b c u0 v0 w0) 3 := by
  have hX : PieceSizeLE (signedOldX mode a u0) 1 := by unfold signedOldX; split <;> simp [AbsPiece.empty,PieceSizeLE,yzPair]
  have hY : PieceSizeLE (signedOldY mode b v0) 1 := by unfold signedOldY; split <;> simp [AbsPiece.empty,PieceSizeLE,corePair]
  have hZ : PieceSizeLE (signedOldZ mode c w0) 1 := by unfold signedOldZ; split <;> simp [AbsPiece.empty,PieceSizeLE,xyPair]
  exact pieceSizeLE_cup hX (pieceSizeLE_cup hY hZ)

/-- The three free prescribed partner pairs. All three are chosen for
convenience, even when one is not used in an external-vertex mode. -/
structure FirstPartnerChoice (X Y Z : Finset G) (B : AbsPiece G G) (a b c : G) where
  u0 : G
  v0 : G
  w0 : G
  ux : u0∈Y ∧ -u0-a∈Z
  vy : v0∈Z ∧ -v0-b∈X
  wz : w0∈X ∧ -w0-c∈Y
  dx : (yzPair u0 (-u0-a)).disj B
  dy : (corePair (-v0-b) v0).disj B
  dz : (xyPair w0 (-w0-c)).disj B
  dxy : (yzPair u0 (-u0-a)).disj (corePair (-v0-b) v0)
  dxz : (yzPair u0 (-u0-a)).disj (xyPair w0 (-w0-c))
  dyz : (corePair (-v0-b) v0).disj (xyPair w0 (-w0-c))

theorem first_partner_choice (X Y Z : Finset G) (B : AbsPiece G G) (a b c : G) (L : ℕ)
    (hB : PieceSizeLE B L)
    (hXY : Fintype.card G+2*(L+2)<X.card+Y.card)
    (hXZ : Fintype.card G+2*(L+2)<X.card+Z.card)
    (hYZ : Fintype.card G+2*(L+2)<Y.card+Z.card) :
    Nonempty (FirstPartnerChoice X Y Z B a b c) := by
  obtain ⟨hx,hy,hz⟩ := hB
  obtain ⟨u,hu,hu',huB,huB'⟩ := choose_complementary_pair Y Z B.y B.z a (by omega)
  let P := yzPair u (-u-a)
  have dP : P.disj B := by simp [P,yzPair,AbsPiece.disj,huB,huB']
  let B1 := B.cup P
  have hB1 := pieceSizeLE_cup (show PieceSizeLE B L from ⟨hx,hy,hz⟩) (pair_size_yz u (-u-a))
  change PieceSizeLE B1 (L+1) at hB1
  obtain ⟨h1x,h1y,h1z⟩ := hB1
  obtain ⟨v,hv,hv',hvB,hvB'⟩ := choose_complementary_pair Z X B1.z B1.x b (by omega)
  let Q := corePair (-v-b) v
  have dQ : Q.disj B1 := by simp [Q,corePair,AbsPiece.disj,hvB,hvB']
  let B2 := B1.cup Q
  have hB2 := pieceSizeLE_cup (show PieceSizeLE B1 (L+1) from ⟨h1x,h1y,h1z⟩) (pair_size_xz (-v-b) v)
  change PieceSizeLE B2 (L+2) at hB2
  obtain ⟨h2x,h2y,h2z⟩ := hB2
  obtain ⟨w,hw,hw',hwB,hwB'⟩ := choose_complementary_pair X Y B2.x B2.y c (by omega)
  let R := xyPair w (-w-c)
  have dR : R.disj B2 := by simp [R,xyPair,AbsPiece.disj,hwB,hwB']
  obtain ⟨dQB,dQP⟩ := AbsPiece.disj_cup_right.mp dQ
  obtain ⟨dR1,dRQ⟩ := AbsPiece.disj_cup_right.mp dR
  obtain ⟨dRB,dRP⟩ := AbsPiece.disj_cup_right.mp dR1
  exact ⟨⟨u,v,w,⟨hu,hu'⟩,⟨hv,hv'⟩,⟨hw,hw'⟩,dP,dQB,dRB,
    AbsPiece.disj_symm dQP,AbsPiece.disj_symm dRP,AbsPiece.disj_symm dRQ⟩⟩

omit [Fintype G] [DecidableEq G] in
theorem FirstPartnerChoice.old_disj {X Y Z : Finset G} {B : AbsPiece G G} {a b c : G}
    (P : FirstPartnerChoice X Y Z B a b c) (mode : Fin 4) :
    (signedOldX mode a P.u0).disj B ∧ (signedOldY mode b P.v0).disj B ∧
    (signedOldZ mode c P.w0).disj B ∧
    (signedOldX mode a P.u0).disj (signedOldY mode b P.v0) ∧
    (signedOldX mode a P.u0).disj (signedOldZ mode c P.w0) ∧
    (signedOldY mode b P.v0).disj (signedOldZ mode c P.w0) := by
  fin_cases mode <;> simp [signedOldX,signedOldY,signedOldZ,P.dx,P.dy,P.dz,P.dxy,P.dxz,P.dyz]

omit [AddCommGroup G] [DecidableEq G] in
theorem nearfull_pair_room {ε : ℝ} {X Y Z : Finset G} {L : ℕ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (_hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z) (hL : (L:ℝ)+2≤ε*(Fintype.card G:ℝ)/100) :
    Fintype.card G+2*(L+2)<X.card+Y.card ∧
    Fintype.card G+2*(L+2)<X.card+Z.card ∧
    Fintype.card G+2*(L+2)<Y.card+Z.card := by
  let n := Fintype.card G
  have he : ε*(n:ℝ)≤(n:ℝ)/100 := by
    have H := mul_le_mul_of_nonneg_right hεsmall (Nat.cast_nonneg n)
    linarith
  unfold NearfullCoreCards at h
  change (((1/2+ε)*(n:ℝ)≤X.card ∧ (1-ε/100)*(n:ℝ)≤Y.card ∧ (1-ε/100)*(n:ℝ)≤Z.card) ∨
    ((1-ε/100)*(n:ℝ)≤X.card ∧ (1/2+ε)*(n:ℝ)≤Y.card ∧ (1-ε/100)*(n:ℝ)≤Z.card) ∨
    ((1-ε/100)*(n:ℝ)≤X.card ∧ (1-ε/100)*(n:ℝ)≤Y.card ∧ (1/2+ε)*(n:ℝ)≤Z.card)) at h
  refine ⟨?_,?_,?_⟩ <;> (apply (Nat.cast_lt (α:=ℝ)).mp; push_cast) <;>
    rcases h with ⟨hX,hY,hZ⟩|⟨hX,hY,hZ⟩|⟨hX,hY,hZ⟩ <;> linarith

end DenseCyclicSums
