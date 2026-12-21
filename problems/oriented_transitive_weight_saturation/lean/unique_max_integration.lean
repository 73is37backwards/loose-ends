module

public import problems.oriented_transitive_weight_saturation.lean.dominant_literal_bridge
public import problems.oriented_transitive_weight_saturation.lean.dominant_ranking_bridge
public import problems.oriented_transitive_weight_saturation.lean.small_active_cost

@[expose] public section

namespace OrientedBlowup

open LargeRole

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {q : ℕ} {w : Fin q → ℕ}

omit [Fintype V] in
private theorem dominant_role_spec (h : Fin q) :
    DominantRoleSpec (A := A) (w := w) h (fun C => dominantRole C h) := by
  refine ⟨fun C x => (dominantRole_big C h x).symm,?_,?_,fun C x => dominantRole_omit C h x⟩
  · intro C x
    exact (dominantRole_left C h x).trans (orderedPrefix_mem C)
  · intro C x
    rw [dominantRole_right]
    constructor
    · rintro ⟨hx,hn⟩
      obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
      have nv : ¬ i.val < h.val+1 := fun e => hn ((orderedPrefix_mem C).mpr ⟨i,e,hi⟩)
      exact ⟨i,by change h.val < i.val; omega,hi⟩
    · rintro ⟨i,lt,hi⟩
      refine ⟨C.part_subset i hi,?_⟩
      intro hx
      obtain ⟨j,hj,hx⟩ := (orderedPrefix_mem C).mp hx
      have eq := C.unique_part hi hx
      subst j
      change h.val < i.val at lt
      omega

/-- The unique maximum suffices; no majority hypothesis is needed. -/
theorem transitive_unique_max_core_small (hA : Oriented A)
    (h : Fin q) (pos : 0 < w h) (dom : ∀ i, i ≠ h → w i < w h)
    (rules : GeneralWeightedCoreRules A (TransArc q) w)
    (initial : Nonempty (DominantWeightedCopy A w)) :
    Fintype.card V ≤ (∑ i,w i)+1 := by
  classical
  by_contra hn
  have large : (∑ i,w i)+2 ≤ Fintype.card V := by omega
  have maxi (i : Fin q) : w i ≤ w h := by
    by_cases e : i = h
    · exact e.symm ▸ le_refl (w h)
    · exact (dom i e).le
  have compare (C D : DominantWeightedCopy A w) (ne : C.part h ≠ D.part h) :
      DominantOneWay h (fun C => dominantRole C h) C D ∨
      DominantOneWay h (fun C => dominantRole C h) D C := by
    have pool := C.max_completion_rigid rules (transArc_tournament q).2 h maxi large
    rcases dominant_pair_bridge hA C D h dom (rules.outside C) (rules.outside D)
        (fun same => dominant_big_eq_of_same_others C D h same pool) ne with f|f
    · exact Or.inl ⟨f.familyArc,f.onArc,f.smallDiff,f.left_fixed,f.right_fixed⟩
    · exact Or.inr ⟨f.familyArc,f.onArc,f.smallDiff,f.left_fixed,f.right_fixed⟩
  exact transitive_dominant_core_of_flow hA h maxi rules initial large
    (fun C => dominantRole C h) (dominant_role_spec h)
    (dominant_pair_flow_of_rank_output hA h pos _ compare)

/-- Exact lower-side count with two isolates for a unique maximal weight. -/
theorem transitive_unique_max_count_of_two_isolates (hA : Oriented A) (hq : 2 ≤ q)
    (hw : ∀ i, 0 < w i) (large : 3 ≤ ∑ i,w i)
    (h : Fin q) (dom : ∀ i, i ≠ h → w i < w h)
    (sat : GeneralWeightedLiteralSat A (TransArc q) w)
    {a b : V} (ab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b) :
    (arcs A).card = ((∑ i,w i)+1).choose 2 := by
  obtain ⟨initial,rules⟩ := transitive_weighted_core_rules hq hw large sat ab ha hb
  have oriented : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  have small := transitive_unique_max_core_small oriented h (hw h) dom rules initial
  exact transitive_weighted_tournament_cost_of_small_active hA hq hw large sat ab ha hb small

end OrientedBlowup

#print axioms OrientedBlowup.transitive_unique_max_core_small
#print axioms OrientedBlowup.transitive_unique_max_count_of_two_isolates
