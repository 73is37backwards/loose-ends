module

public import problems.oriented_tournament_blowup_saturation.lean.tournament_zones
public import problems.oriented_tournament_blowup_saturation.lean.zone_rank_agreement

/-! Any two partial copies identify the same ordered cyclic zones and
acyclic runs on their common vertex set. -/

@[expose] public section

namespace TournamentZones

open OrientedBlowup

variable {V I : Type*} [DecidableEq V] [Fintype I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

theorem copy_coarse_rank_agreement (C D : Copy A Q s) (S : Finset V)
    (subC : S ⊆ C.carrier) (subD : S ⊆ D.carrier)
    (lossC : (C.carrier \ S).card < s) (lossD : (D.carrier \ S).card < s)
    (level rank : I → ℕ) (cyclic : ℕ → Prop) (noself : ∀ i, ¬ Q i i)
    (asym : ∀ x y, A x y → ¬ A y x)
    (forward : ∀ ⦃i j⦄, level i < level j → Q i j)
    (strong : ∀ z, cyclic z → StrongOn Q {i | level i = z})
    (wide : ∀ z, cyclic z → 2 ≤ (indicesInZone level z).card)
    (small : ∀ z, ¬ cyclic z → (indicesInZone level z).card ≤ 1)
    (crank : ∀ i j, cyclic (level i) → (rank i = rank j ↔ level i = level j))
    (arank : ∀ i j, ¬cyclic (level i) → ¬cyclic (level j) →
      (rank i = rank j ↔ SameAcyclicRun level cyclic i j))
    (ordered : ∀ ⦃i j⦄, rank i < rank j → Q i j) (x : ↥S) :
    rank (copyFine C S subC x) = rank (copyFine D S subD x) := by
  classical
  let H := fun u v : ↥S => A u.val v.val
  let left := rank ∘ copyFine C S subC
  let right := rank ∘ copyFine D S subD
  have largeC := copy_restriction_large_scc_iff C S subC lossC level cyclic noself asym
    @forward strong wide small
  have largeD := copy_restriction_large_scc_iff D S subD lossD level cyclic noself asym
    @forward strong wide small
  have iscyc (u : ↥S) :
      cyclic (level (copyFine C S subC u)) ↔ cyclic (level (copyFine D S subD u)) :=
    (largeC u).1.symm.trans (largeD u).1
  have wholeC (u v : ↥S) (hu : cyclic (level (copyFine C S subC u))) :
      left u = left v ↔ v ∈ component H u := by
    rw [(largeC u).2 hu]
    exact (crank _ _ hu).trans eq_comm
  have wholeD (u v : ↥S) (hu : cyclic (level (copyFine D S subD u))) :
      right u = right v ↔ v ∈ component H u := by
    rw [(largeD u).2 hu]
    exact (crank _ _ hu).trans eq_comm
  have fibres (u v : ↥S) : left u = left v ↔ right u = right v := by
    by_cases hu : cyclic (level (copyFine C S subC u))
    · exact (wholeC u v hu).trans (wholeD u v ((iscyc u).mp hu)).symm
    · by_cases hv : cyclic (level (copyFine C S subC v))
      · exact eq_comm.trans ((wholeC v u hv).trans (wholeD v u ((iscyc v).mp hv)).symm) |>.trans eq_comm
      · have huD := mt (iscyc u).mpr hu
        have hvD := mt (iscyc v).mpr hv
        have leftRun := copy_restriction_same_run_iff_profile C S subC lossC
          level cyclic noself asym @forward strong wide small hu hv
        have rightRun := copy_restriction_same_run_iff_profile D S subD lossD
          level cyclic noself asym @forward strong wide small huD hvD
        apply (arank _ _ hu hv).trans
        apply leftRun.trans
        exact rightRun.symm.trans (arank _ _ huD hvD).symm
  have sameRange (t : ℕ) : (∃ u, left u = t) ↔ ∃ u, right u = t := by
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨v,e⟩ := copyFine_surjective D S subD lossD (copyFine C S subC u)
      exact ⟨v,(congrArg rank e).trans hu⟩
    · rintro ⟨u,hu⟩
      obtain ⟨v,e⟩ := copyFine_surjective C S subC lossC (copyFine D S subD u)
      exact ⟨v,(congrArg rank e).trans hu⟩
  have step (E : Copy A Q s) (ss : S ⊆ E.carrier) (u v : ↥S)
      (lt : rank (copyFine E S ss u) < rank (copyFine E S ss v)) : H u v := by
    have ne : copyFine E S ss u ≠ copyFine E S ss v :=
      fun e => (Nat.ne_of_lt lt) (congrArg rank e)
    exact (E.cross _ _ ne _ (copyFine_mem E S ss u) _ (copyFine_mem E S ss v)).mpr (ordered lt)
  exact rank_eq_of_common_relation H left right sameRange fibres
    (by intro u v h; exact asym u.val v.val h)
    (by intro u v h; exact step C subC u v h)
    (by intro u v h; exact step D subD u v h) x

end TournamentZones
