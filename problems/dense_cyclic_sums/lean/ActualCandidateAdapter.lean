module
public import problems.dense_cyclic_sums.lean.ActualFormAdapter
public import problems.dense_cyclic_sums.lean.RawLocalLift
public import problems.dense_cyclic_sums.lean.MarkedSupportLift

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C]

def activeCandidateRep {m : ℕ} (a b c t : Fin m → G)
    (f : G → C) (u v w : G) (h : FormalHelper m) : AbsPiece G C :=
  liftSignedPiece f (signedHelperPair a b c t h (activeCandidateParam u v w h))

theorem activeCandidateRep_old {m : ℕ} (a b c t : Fin m → G)
    (f : G → C) (u v w : G) (j : FormalActive m) :
    activeReplacement (activeCandidateRep a b c t f u v w) j =
      liftSignedPiece f (signedOlds (activeMode j)
        (formalLabelX a b t (formalActiveX m j))
        (formalLabelY a b t (formalActiveY m j))
        (formalLabelZ a b c (formalActiveZ m j)) u v w) := by
  unfold activeCandidateRep
  rw [lift_active_replacement,signed_active_replacement,activeOldParam_candidate]

theorem activeCandidate_pair_sub {m : ℕ} (a b c t : Fin m → G)
    (u v w : G) (j : FormalActive m) (h : FormalHelper m)
    (hh : helperActiveOwner h=j) :
    (signedHelperPair a b c t h (activeCandidateParam u v w h)).sub
      (signedOlds (activeMode j)
        (formalLabelX a b t (formalActiveX m j))
        (formalLabelY a b t (formalActiveY m j))
        (formalLabelZ a b c (formalActiveZ m j)) u v w) := by
  have H : h∈helperFiber helperActiveOwner j := by simp [helperFiber,hh]
  have Hsub := tagPiece_sub.mp (tag_pieceUnion_member
    (P := fun h => signedHelperPair a b c t h (activeCandidateParam u v w h)) H)
  change _ ∧ _ ∧ _ at Hsub
  have he : activeReplacement (fun h => signedHelperPair a b c t h (activeCandidateParam u v w h)) j =
      signedOlds (activeMode j)
        (formalLabelX a b t (formalActiveX m j))
        (formalLabelY a b t (formalActiveY m j))
        (formalLabelZ a b c (formalActiveZ m j)) u v w := by
    rw [signed_active_replacement,activeOldParam_candidate]
  change (signedHelperPair a b c t h (activeCandidateParam u v w h)).sub _ at Hsub
  exact he ▸ Hsub

omit [DecidableEq G] in
theorem activePair_x {m : ℕ} (a b c t : Fin m → G)
    (u v w : G) (j : FormalActive m) (h : Fin m×Bool)
    (hh : helperActiveOwner (0,h)=j) :
    signedHelperPair a b c t (0,h) (activeCandidateParam u v w (0,h)) =
      signedOldX (activeMode j) (formalLabelX a b t (formalActiveX m j)) u := by
  rw [helperActiveOwner_x] at hh
  have hm : activeMode j≠1 := by
    rcases j with j|j
    · simp [activeMode]
    · rcases j with j|j
      · simp [formalActiveX] at hh
      · simp [activeMode]
  simp [signedHelperPair,formalHelperLabel,activeCandidateParam,signedOldX,hh,hm]

omit [DecidableEq G] in
theorem activePair_y {m : ℕ} (a b c t : Fin m → G)
    (u v w : G) (j : FormalActive m) (h : Fin m×Bool)
    (hh : helperActiveOwner (1,h)=j) :
    signedHelperPair a b c t (1,h) (activeCandidateParam u v w (1,h)) =
      signedOldY (activeMode j) (formalLabelY a b t (formalActiveY m j)) v := by
  rw [helperActiveOwner_y] at hh
  have hm : activeMode j≠2 := by
    rcases j with j|j
    · simp [activeMode]
    · rcases j with j|j
      · simp [activeMode]
      · simp [formalActiveY] at hh
  simp [signedHelperPair,formalHelperLabel,activeCandidateParam,signedOldY,hh,hm]

omit [DecidableEq G] in
theorem activePair_z {m : ℕ} (a b c t : Fin m → G)
    (u v w : G) (j : FormalActive m) (h : Fin m×Bool)
    (hh : helperActiveOwner (2,h)=j) :
    signedHelperPair a b c t (2,h) (activeCandidateParam u v w (2,h)) =
      signedOldZ (activeMode j) (formalLabelZ a b c (formalActiveZ m j)) w := by
  rw [helperActiveOwner_z] at hh
  have hm : activeMode j≠3 := by
    rcases j with j|j
    · simp [formalActiveZ] at hh
    · rcases j with j|j <;> simp [activeMode]
  simp [signedHelperPair,formalHelperLabel,activeCandidateParam,signedOldZ,hh,hm]

omit [DecidableEq G] in
theorem activeCandidate_pair_disj {m : ℕ} (a b c t : Fin m → G)
    (u v w : G) (j : FormalActive m)
    (hxy : (signedOldX (activeMode j) (formalLabelX a b t (formalActiveX m j)) u).disj
      (signedOldY (activeMode j) (formalLabelY a b t (formalActiveY m j)) v))
    (hxz : (signedOldX (activeMode j) (formalLabelX a b t (formalActiveX m j)) u).disj
      (signedOldZ (activeMode j) (formalLabelZ a b c (formalActiveZ m j)) w))
    (hyz : (signedOldY (activeMode j) (formalLabelY a b t (formalActiveY m j)) v).disj
      (signedOldZ (activeMode j) (formalLabelZ a b c (formalActiveZ m j)) w))
    (h k : FormalHelper m) (hh : helperActiveOwner h=j) (hk : helperActiveOwner k=j) (hn : h≠k) :
    (signedHelperPair a b c t h (activeCandidateParam u v w h)).disj
      (signedHelperPair a b c t k (activeCandidateParam u v w k)) := by
  rcases h with ⟨i,h⟩
  rcases k with ⟨l,k⟩
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  have hl : l=0 ∨ l=1 ∨ l=2 := by omega
  rcases hi with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl
  · exfalso
    rw [helperActiveOwner_x] at hh hk
    exact hn (congrArg (fun q => (0,q)) (Sum.inr.inj (hh.symm.trans hk)))
  · rw [activePair_x a b c t u v w j h hh,activePair_y a b c t u v w j k hk]
    exact hxy
  · rw [activePair_x a b c t u v w j h hh,activePair_z a b c t u v w j k hk]
    exact hxz
  · rw [activePair_y a b c t u v w j h hh,activePair_x a b c t u v w j k hk]
    exact AbsPiece.disj_symm hxy
  · exfalso
    rw [helperActiveOwner_y] at hh hk
    exact hn (congrArg (fun q => (1,q)) (Sum.inr.inj (hh.symm.trans hk)))
  · rw [activePair_y a b c t u v w j h hh,activePair_z a b c t u v w j k hk]
    exact hyz
  · rw [activePair_z a b c t u v w j h hh,activePair_x a b c t u v w j k hk]
    exact AbsPiece.disj_symm hxz
  · rw [activePair_z a b c t u v w j h hh,activePair_y a b c t u v w j k hk]
    exact AbsPiece.disj_symm hyz
  · exfalso
    rw [helperActiveOwner_z] at hh hk
    exact hn (congrArg (fun q => (2,q)) (Sum.inr.inj (hh.symm.trans hk)))

theorem liftPiece_sub (f : G → C) {P Q : AbsPiece G G} (h : P.sub Q) :
    (liftSignedPiece f P).sub (liftSignedPiece f Q) :=
  ⟨Finset.image_subset_image h.1,h.2.1,Finset.image_subset_image h.2.2⟩

omit [AddCommGroup G] in
theorem actual_cup_sub_left (P Q : AbsPiece G C) : P.sub (P.cup Q) :=
  ⟨Finset.subset_union_left,Finset.subset_union_left,Finset.subset_union_left⟩

omit [AddCommGroup G] in
theorem actual_cup_sub_right (P Q : AbsPiece G C) : Q.sub (P.cup Q) :=
  ⟨Finset.subset_union_right,Finset.subset_union_right,Finset.subset_union_right⟩

omit [AddCommGroup G] [DecidableEq G] [DecidableEq C] in
theorem actual_disj_sub_right {P Q R : AbsPiece G C} (h : P.disj Q) (hsub : R.sub Q) : P.disj R :=
  ⟨Disjoint.mono_right hsub.1 h.1,Disjoint.mono_right hsub.2.1 h.2.1,
    Disjoint.mono_right hsub.2.2 h.2.2⟩

omit [AddCommGroup G] in
theorem actual_cup_rearrange (H O P : AbsPiece G C) :
    (H.cup O).cup P=(H.cup P).cup O := by
  simp [AbsPiece.cup,Finset.union_left_comm,Finset.union_comm]

/-- Raw or enlarged active gadget; the extra partner piece may be empty. -/
theorem actual_activated_candidate (I : DenseInstance G C)
    {m : ℕ} (a b c t : Fin (m+1) → G) (X Y Z : Finset G)
    (hcharge : ∑ i, (a i+b i+c i)=0)
    (ht : t=formalPotential (fun i => a i+b i+c i))
    (hX : ∀ i,a i∈X) (hY : ∀ i,b i∈Y) (hZ : ∀ i,c i∈Z)
    (j : FormalActive (m+1)) (F : Finset (CoreEdge G))
    (W : CoreActiveCandidate F (actualCoreActiveForm a b c t X Y Z hcharge ht hX hY hZ j))
    (f : G → C) (x : C)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hx : activeMode j=1 → x∈I.X ∧ I.label x=formalLabelX a b t (formalActiveX _ j))
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    (P : AbsPiece G C)
    (hP : ∃ M, PerfectOn I P M)
    (hPR : P.disj (liftSignedPiece f W.occupied))
    (hPE : P.disj (physicalExternal (activeMode j) x
      (formalLabelY a b t (formalActiveY _ j)) (formalLabelZ a b c (formalActiveZ _ j))))
    (U : Finset (AbsVertex G C))
    (hU : tagPiece ((liftSignedPiece f W.occupied).cup P)⊆U) :
    ActivatedCandidate I j (physicalExternal (activeMode j) x
      (formalLabelY a b t (formalActiveY _ j)) (formalLabelZ a b c (formalActiveZ _ j)))
      ((liftSignedPiece f W.occupied).cup P) U
      (activeCandidateRep a b c t f W.u0 W.v0 W.w0) (formalPairValid a b c t X Y Z f) := by
  let A := actualCoreActiveForm a b c t X Y Z hcharge ht hX hY hZ j
  let H := liftSignedPiece f W.helper
  let O := liftSignedPiece f W.olds
  let E := physicalExternal (activeMode j) x (formalLabelY a b t (formalActiveY _ j))
    (formalLabelZ a b c (formalActiveZ _ j))
  have hOcc : liftSignedPiece f W.occupied=H.cup O := by simp [CoreActiveCandidate.occupied,H,O]
  have hO : activeReplacement (activeCandidateRep a b c t f W.u0 W.v0 W.w0) j=O := by
    rw [activeCandidateRep_old];rfl
  have hcore : W.occupied.sub ⟨X,Y,Z⟩ := by
    obtain ⟨M,hM⟩ := W.perfect
    exact core_perfect_piece_subset hM
  have hOld : W.olds.sub ⟨X,Y,Z⟩ := AbsPiece.sub_trans (AbsPiece.cup_sub_right _ _) hcore
  have hpair (h : FormalHelper (m+1)) (hh : helperActiveOwner h=j) :
      (signedHelperPair a b c t h (activeCandidateParam W.u0 W.v0 W.w0 h)).sub W.olds :=
    activeCandidate_pair_sub a b c t W.u0 W.v0 W.w0 j h hh
  have hD (h k : FormalHelper (m+1)) (hh : helperActiveOwner h=j)
      (hk : helperActiveOwner k=j) (hn : h≠k) :=
    activeCandidate_pair_disj a b c t W.u0 W.v0 W.w0 j W.dxy W.dxz W.dyz h k hh hk hn
  refine ⟨hU,?_,?_,?_,?_,?_⟩
  · intro h hh
    apply tagPiece_sub.mp
    exact (tagPiece_sub.mpr (liftPiece_sub f (hpair h hh))).trans
      ((tagPiece_sub.mpr (liftPiece_sub f (AbsPiece.cup_sub_right W.helper W.olds))).trans
        (tagPiece_sub.mpr (actual_cup_sub_left _ _)))
  · intro h k hh hk hn
    exact liftSignedPiece_disjoint I f (hD h k hh hk hn)
      (fun z hz => (hf z ((hOld.1) ((hpair h hh).1 hz))).2)
      (fun z hz => (hf z ((hOld.1) ((hpair k hk).1 hz))).2)
  · intro h hh
    exact ⟨activeCandidateParam W.u0 W.v0 W.w0 h,rfl,AbsPiece.sub_trans (hpair h hh) hOld⟩
  · obtain ⟨_,hb,ha⟩ := lift_raw_active_candidate I X Y Z F A W f x hf hx hy hz
    obtain ⟨M,hM⟩ := hb
    obtain ⟨N,hN⟩ := hP
    exact ⟨M∪N,by
      rw [hOcc]
      exact perfect_union_disj hM hN (by rw [←hOcc]; exact piece_disj_symm hPR)⟩
  · obtain ⟨hHO,hb,ha⟩ := lift_raw_active_candidate I X Y Z F A W f x hf hx hy hz
    obtain ⟨M,hM⟩ := ha
    obtain ⟨N,hN⟩ := hP
    have hPH : P.disj H := actual_disj_sub_right hPR (by rw [hOcc]; exact actual_cup_sub_left _ _)
    have hPO : P.disj O := actual_disj_sub_right hPR (by rw [hOcc]; exact actual_cup_sub_right _ _)
    have hHP : (H.cup P).disj O := piece_disj_cup_left hHO hPO
    rw [hOcc,hO,actual_cup_rearrange,piece_cup_diff_cancel hHP]
    change PerfectOn I (((H.cup O).diff O).cup E) M at hM
    rw [piece_cup_diff_cancel hHO] at hM
    have hu := perfect_union_disj hM hN (piece_disj_cup_left (piece_disj_symm hPH) (piece_disj_symm hPE))
    refine ⟨M∪N,?_⟩
    change PerfectOn I ((H.cup P).cup E) (M∪N)
    rw [←actual_cup_rearrange H E P]
    exact hu

theorem actual_base_candidate (I : DenseInstance G C)
    {m : ℕ} (a b c t : Fin m → G) (X Y Z : Finset G)
    (f : G → C) (p : FormalHelper m → AbsPiece G C)
    (hp : ∀ h,formalPairValid a b c t X Y Z f h (p h))
    (hd : ∀ h k,h≠k→(p h).disj (p k))
    (i : Fin m × Bool) (F : Finset (CoreEdge G))
    (W : CoreBaseCandidate F (actualCoreBaseForm a b c t X Y Z f p hp hd i))
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    (P : AbsPiece G C) (hP : ∃ M, PerfectOn I P M)
    (hPH : P.disj (liftSignedPiece f W.helper))
    (hPO : P.disj (baseReplacement p i))
    (U : Finset (AbsVertex G C))
    (hU : tagPiece ((liftSignedPiece f W.helper).cup P)⊆U) :
    BaseCandidate I i ((liftSignedPiece f W.helper).cup P) U p := by
  let A := actualCoreBaseForm a b c t X Y Z f p hp hd i
  have H := lift_raw_base_candidate I X Y Z F A W f hf hy hz
  obtain ⟨⟨M,hM⟩,⟨N,hN⟩⟩ := H
  obtain ⟨Q,hQ⟩ := hP
  have hO : liftSignedPiece f A.olds=baseReplacement p i :=
    actualCoreBaseForm_olds a b c t X Y Z f p hp hd i
  rw [hO] at hN
  refine ⟨hU,⟨M∪Q,perfect_union_disj hM hQ (piece_disj_symm hPH)⟩,⟨N∪Q,?_⟩⟩
  rw [←actual_cup_rearrange]
  exact perfect_union_disj hN hQ (piece_disj_cup_left (piece_disj_symm hPH) (piece_disj_symm hPO))

end DenseCyclicSums
