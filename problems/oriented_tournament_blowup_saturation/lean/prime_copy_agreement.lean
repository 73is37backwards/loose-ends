module

public import problems.oriented_tournament_blowup_saturation.lean.copy_zone_alignment
public import problems.oriented_tournament_blowup_saturation.lean.coarse_zone_certificate
public import problems.oriented_tournament_blowup_saturation.lean.coarse_direction

/-! Prime local partitions align inside a common cyclic zone. -/

@[expose] public section

namespace TournamentZones

open OrientedBlowup

variable {V I : Type*} [DecidableEq V] [Fintype I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

noncomputable def localCopyPartition (hQ : Tournament Q)
    (E : Copy A Q s) (S : Finset V) (subE : S ⊆ E.carrier)
    (lossE : (E.carrier \ S).card < s) (z : HasZone Q)
    (X : Set (↥S)) (align : ∀ u, u ∈ X ↔ coarseLevel Q (copyFine E S subE u) = z.1) :
    Partition (fun u v : ↥X => A u.val.val v.val.val) (zonePacket hQ z).arc := by
  let f (u : ↥X) : ZoneMembers Q z := ⟨copyFine E S subE u.val, (align u.val).mp u.2⟩
  let P := (zonePacket hQ z).part
  refine ⟨fun u => P.label (f u), ?_, ?_⟩
  · intro j
    obtain ⟨i,hi⟩ := P.onto j
    obtain ⟨u,hu⟩ := copyFine_surjective E S subE lossE i.val
    have huZ : u ∈ X := (align u).mpr ((congrArg (coarseLevel Q) hu).trans i.2)
    exact ⟨⟨u,huZ⟩,(congrArg P.label (Subtype.ext hu)).trans hi⟩
  · intro u v ne
    have ne' : copyFine E S subE u.val ≠ copyFine E S subE v.val :=
      fun h => ne (congrArg P.label (Subtype.ext h))
    exact (E.cross _ _ ne' _ (copyFine_mem E S subE u.val)
      _ (copyFine_mem E S subE v.val)).trans (P.cross (f u) (f v) ne)

theorem coarse_copy_agreement (hQ : Tournament Q) (hA : Oriented A)
    (C D : Copy A Q s) (loss : (C.exchange D).card < s) :
    C.CoarseAgreement D (coarseLabel hQ) := by
  classical
  let S := C.carrier ∩ D.carrier
  have subC : S ⊆ C.carrier := Finset.inter_subset_left
  have subD : S ⊆ D.carrier := Finset.inter_subset_right
  have difC : C.carrier \ S = C.carrier \ D.carrier := by
    ext x; simp [S]
  have difD : D.carrier \ S = D.carrier \ C.carrier := by
    ext x; simp [S]
  have lossD : (D.carrier \ S).card < s := difD.symm ▸ loss
  have lossC : (C.carrier \ S).card < s := by
    rw [difC,C.card_diff_comm D]
    exact loss
  have lev (u : ↥S) : coarseLevel Q (copyFine C S subC u) =
      coarseLevel Q (copyFine D S subD u) := by
    refine copy_coarse_rank_agreement C D S subC subD lossC lossD
      (sccLevel Q) (coarseLevel Q) (sccCyclic Q) hQ.1.1 (fun _ _ => hA.2 _ _)
      (by intro i j h; exact sccLevel_forward hQ h)
      (fun z _ => strongOn_sccLevel hQ z) ?_ ?_ ?_ ?_
      (by intro i j h; exact coarseLevel_forward hQ h) u
    · intro z hz
      rwa [← sccIndices_eq_indicesInZone Q z]
    · intro z hz
      rw [← sccIndices_eq_indicesInZone Q z]
      exact sccLevel_noncyclic_small hz
    · intro i j h
      exact zoneLevel_eq_iff_of_cyclic h
    · intro i j hi hj
      exact zoneLevel_eq_same_acyclic_run hQ hi hj
  have agreement (u v : ↥S) :
      coarseLabel hQ (copyFine C S subC u) = coarseLabel hQ (copyFine C S subC v) ↔
      coarseLabel hQ (copyFine D S subD u) = coarseLabel hQ (copyFine D S subD v) := by
    let x := copyFine C S subC u
    let y := copyFine C S subC v
    let x' := copyFine D S subD u
    let y' := copyFine D S subD v
    change coarseLabel hQ x = coarseLabel hQ y ↔ coarseLabel hQ x' = coarseLabel hQ y'
    have ec : coarseLevel Q x = coarseLevel Q x' := lev u
    have ed : coarseLevel Q y = coarseLevel Q y' := lev v
    by_cases same : coarseLevel Q x = coarseLevel Q y
    · let z := zoneOf Q x
      have ex : coarseLevel Q x = z.1 := rfl
      have ey : coarseLevel Q y = z.1 := same.symm
      have ex' : coarseLevel Q x' = z.1 := ec.symm
      have ey' : coarseLevel Q y' = z.1 := ed.symm.trans ey
      by_cases cy : zoneCyclic z.1
      · let X : Set (↥S) := {w | coarseLevel Q (copyFine C S subC w) = z.1}
        let L := localCopyPartition hQ C S subC lossC z X (fun _ => Iff.rfl)
        let R := localCopyPartition hQ D S subD lossD z X (fun w => by
          change coarseLevel Q (copyFine C S subC w) = z.1 ↔
            coarseLevel Q (copyFine D S subD w) = z.1
          rw [lev w])
        have packet := (zonePacket hQ z).cyclic cy
        let : Nontrivial (Fin (zonePacket hQ z).size) :=
          Fintype.one_lt_card_iff_nontrivial.mp (by simpa only [Fintype.card_fin] using
            (show 1 < (zonePacket hQ z).size by have := packet.1; omega))
        have rigid := partition_rigid L R packet.2.2
          ((zonePacket hQ z).tournament.mixed_of_strong packet.2.1)
          (x := (⟨u,ex⟩ : ↥X)) (y := (⟨v,ey⟩ : ↥X))
        exact (coarseLabel_eq_iff_at hQ z ex ey).trans
          (rigid.trans (coarseLabel_eq_iff_at hQ z ex' ey').symm)
      · exact iff_of_true (coarseLabel_eq_of_common_acyclic hQ same cy)
          (coarseLabel_eq_of_common_acyclic hQ (ex'.trans ey'.symm) (by rwa [ex']))
    · have l : coarseLabel hQ x ≠ coarseLabel hQ y :=
        fun e => same (congrArg (fun p : CoarseType hQ => p.1.1) e)
      have r : coarseLabel hQ x' ≠ coarseLabel hQ y' := fun e => same
        (ec.trans ((congrArg (fun p : CoarseType hQ => p.1.1) e).trans ed.symm))
      exact iff_of_false l r
  intro i j k l x y hxi hxj hyk hyl
  let a : ↥S := ⟨x,Finset.mem_inter.mpr ⟨C.part_subset i hxi,D.part_subset j hxj⟩⟩
  let b : ↥S := ⟨y,Finset.mem_inter.mpr ⟨C.part_subset k hyk,D.part_subset l hyl⟩⟩
  have ha := agreement a b
  rw [(copyFine_eq_iff C S subC a i).mpr hxi, (copyFine_eq_iff D S subD a j).mpr hxj,
    (copyFine_eq_iff C S subC b k).mpr hyk, (copyFine_eq_iff D S subD b l).mpr hyl] at ha
  exact ha

end TournamentZones
