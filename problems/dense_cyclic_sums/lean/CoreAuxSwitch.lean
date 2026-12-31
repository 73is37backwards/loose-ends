module
public import problems.dense_cyclic_sums.lean.CoreLocalGlue

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Auxiliary pairs with fixed charge in the Y,Z classes. -/
theorem core_yz_aux_switch (X Y Z : Finset G) (B : AbsPiece G G) (F : Finset (CoreEdge G))
    (a u0 u : G) (D L : ℕ) (hne : u≠u0)
    (hu0 : u0∈Y) (hu : u∈Y) (hz0 : -u0-a∈Z) (hz : -u-a∈Z)
    (hD : CoreDegreeBound F D) (hR : CoreAllLinkRoom X Y Z D L)
    (hB : PieceSizeLE B L) :
    Nonempty (CoreSwitch X Y Z F B (yzPair u0 (-u0-a)) (yzPair u (-u-a))) := by
  let g := u-u0
  have hg : g≠0 := sub_ne_zero.mpr hne
  have hr : -u0-a-g=-u-a := by dsimp [g]; abel
  have hs : g-(-u0)=u := by dsimp [g]; abel
  obtain ⟨S⟩ := core_link_switch_room Z X Y (pieceRot (pieceRot B))
    ((F.image coreRot).image coreRot) g (-u0-a) (-u0) D L hg hz0
    (by rwa [hr]) (by simpa) (by rwa [hs])
    (coreDegreeBound_rotate (coreDegreeBound_rotate hD)) hR.2.2
    (pieceSizeLE_rotate (pieceSizeLE_rotate hB))
  have V := S.rotate
  simp only [coreRot_image_three,pieceRot_three,hr,hs,neg_neg] at V
  exact ⟨V⟩

/-- Auxiliary pairs with fixed charge in the X,Y classes. -/
theorem core_xy_aux_switch (X Y Z : Finset G) (B : AbsPiece G G) (F : Finset (CoreEdge G))
    (c w0 w : G) (D L : ℕ) (hne : w≠w0)
    (hw0 : w0∈X) (hw : w∈X) (hy0 : -w0-c∈Y) (hy : -w-c∈Y)
    (hD : CoreDegreeBound F D) (hR : CoreAllLinkRoom X Y Z D L)
    (hB : PieceSizeLE B L) :
    Nonempty (CoreSwitch X Y Z F B (xyPair w0 (-w0-c)) (xyPair w (-w-c))) := by
  let g := w-w0
  have hg : g≠0 := sub_ne_zero.mpr hne
  have hr : -w0-c-g=-w-c := by dsimp [g]; abel
  have hs : g-(-w0)=w := by dsimp [g]; abel
  obtain ⟨S⟩ := core_link_switch_room Y Z X (pieceRot B)
    (F.image coreRot) g (-w0-c) (-w0) D L hg hy0
    (by rwa [hr]) (by simpa) (by rwa [hs])
    (coreDegreeBound_rotate hD) hR.2.1 (pieceSizeLE_rotate hB)
  have V := S.rotate.rotate
  simp only [coreRot_image_three,pieceRot_three,hr,hs,neg_neg] at V
  exact ⟨V⟩

/-- Auxiliary pairs with fixed charge in the X,Z classes. -/
theorem core_xz_aux_switch (X Y Z : Finset G) (B : AbsPiece G G) (F : Finset (CoreEdge G))
    (b v0 v : G) (D L : ℕ) (hne : v≠v0)
    (hv0 : v0∈Z) (hv : v∈Z) (hx0 : -v0-b∈X) (hx : -v-b∈X)
    (hD : CoreDegreeBound F D) (hR : CoreAllLinkRoom X Y Z D L)
    (hB : PieceSizeLE B L) :
    Nonempty (CoreSwitch X Y Z F B (corePair (-v0-b) v0) (corePair (-v-b) v)) := by
  let g := v-v0
  have hg : g≠0 := sub_ne_zero.mpr hne
  have hr : -v0-b-g=-v-b := by dsimp [g]; abel
  have hs : g-(-v0)=v := by dsimp [g]; abel
  obtain ⟨S⟩ := core_link_switch_room X Y Z B F g (-v0-b) (-v0) D L hg hx0
    (by rwa [hr]) (by simpa) (by rwa [hs]) hD hR.1 hB
  simpa only [hr,hs,neg_neg] using (Nonempty.intro S)

end DenseCyclicSums
