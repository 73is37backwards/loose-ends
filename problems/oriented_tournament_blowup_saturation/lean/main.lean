module

public import problems.oriented_tournament_blowup_saturation.lean.prime_copy_agreement
public import problems.oriented_tournament_blowup_saturation.lean.transitive_reindex
public import problems.oriented_tournament_blowup_saturation.lean.twin_free_literal_conditional

/-! Exact eventual oriented saturation for independent equal blow-ups
of a nontransitive tournament plus one disjoint arc. The transitive
formula is in the imported module `transitive_final`. -/

@[expose] public section

namespace OrientedBlowup

open TournamentZones

variable {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

omit [DecidableEq I] in
theorem nontransitive_card_ge_three (hQ : Tournament Q) (nt : ¬ IsTrans I Q) :
    3 ≤ Fintype.card I := by
  let : Fintype (CoarseType hQ) := coarseFintype hQ
  exact (coarseType_card_ge_three hQ nt).trans
    (Fintype.card_le_of_surjective (coarseLabel hQ) (coarseLabel_onto hQ))

theorem nontransitive_core_size (C : Copy A Q s) (h : CoreRules A Q s)
    (hA : Oriented A) (hQ : Tournament Q) (nt : ¬ IsTrans I Q) (hs : 2 ≤ s) :
    Fintype.card V = (Fintype.card I+1)*s := by
  classical
  have hq := nontransitive_card_ge_three hQ nt
  refine core_size_of_agreement C h hQ.2 (by omega) (by omega)
    (coarseLabel hQ) (coarseArc hQ) ?_ ?_ ?_ ?_ ?_
  · intro j
    have le := coarseFibre_add_two_le hQ nt (coarseLabel hQ j)
    have e : indicesInZone (coarseLabel hQ) (coarseLabel hQ j) =
        Finset.univ.filter (fun k : I => coarseLabel hQ k = coarseLabel hQ j) := by
      ext k
      simp [indicesInZone]
    rw [e] at le
    omega
  · intro i j ne
    exact (buildCoarseZoneDirections hQ).separate_lift (coarseLabel_onto hQ) ne
  · intro i j ne
    exact (coarsePartition hQ).cross i j ne
  · intro D ht
    exact coarse_copy_agreement hQ hA C D ht
  · exact missing_residue_le C h hQ.2 hA.1 (by omega) (by omega)

theorem classified_nontransitive_literal_saturation
    (hT : Tournament Q) (nt : ¬ IsTrans I Q) (hs : 2 ≤ s)
    (hn : 2*constSize I s+2 ≤ Fintype.card W)
    (hn' : (Fintype.card I+1)*s+2 ≤ Fintype.card W) :
    (HasTwinFreeCompletion Q →
      (∃ B : W → W → Prop, Oriented B ∧ LiteralSat B Q s ∧ (arcs B).card = constSize I s) ∧
      (∀ B : W → W → Prop, Oriented B → LiteralSat B Q s → constSize I s ≤ (arcs B).card)) ∧
    (¬ HasTwinFreeCompletion Q →
      (∃ B : W → W → Prop, Oriented B ∧ LiteralSat B Q s ∧
          (arcs B).card ≤ 2*(Fintype.card I*s)*Fintype.card W) ∧
      (∀ B : W → W → Prop, Oriented B → LiteralSat B Q s →
          Fintype.card W ≤ 2*(arcs B).card+1)) := by
  exact classified_twin_free_literal_saturation_of_size
    (fun _ C h hA => nontransitive_core_size C h hA hT nt hs)
    hT hs (nontransitive_card_ge_three hT nt) hn hn'

end OrientedBlowup
