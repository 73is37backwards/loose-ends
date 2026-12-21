module

public import problems.oriented_transitive_weight_saturation.lean.dominant_families
public import problems.oriented_transitive_weight_saturation.lean.max_completion
public import problems.oriented_transitive_weight_saturation.lean.literal_avoidance

@[expose] public section

namespace OrientedBlowup

open LargeRole

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {q : ℕ} {w : Fin q → ℕ}

abbrev DominantWeightedCopy (A : V → V → Prop) (w : Fin q → ℕ) :=
  WeightedCopy A (TransArc q) w

/-- Apart from literal validity, the ranking module supplies the following
canonical roles for a copy. Using an interface avoids duplicating its definitions. -/
structure DominantRoleSpec (h : Fin q)
    (role : DominantWeightedCopy A w → V → LargeRole) : Prop where
  big : ∀ C x, x ∈ C.part h ↔ role C x = .big
  left : ∀ C x, role C x = .left ↔ ∃ j, j < h ∧ x ∈ C.part j
  right : ∀ C x, role C x = .right ↔ ∃ j, h < j ∧ x ∈ C.part j
  omit_role : ∀ C x, role C x = .omit ↔ x ∉ C.carrier

/-- The ranking output, separated from saturation and completion. -/
structure DominantPairFlow (h : Fin q)
    (role : DominantWeightedCopy A w → V → LargeRole) : Prop where
  small : ∀ (C D : DominantWeightedCopy A w), (C.part h \ D.part h).card < (C.part h).card
  direction : ∀ (C D : DominantWeightedCopy A w), C.part h ≠ D.part h →
    largePartArc A (C.part h) (D.part h) ∨ largePartArc A (D.part h) (C.part h)
  flow : ∀ (C D : DominantWeightedCopy A w), largePartArc A (C.part h) (D.part h) → OnArc A (role C) (role D)
  lose : ∀ (C D : DominantWeightedCopy A w) x, largePartArc A (C.part h) (D.part h) → role C x = .big → role D x = .omit →
    ∀ y, role C y = .left ↔ role D y = .left
  gain : ∀ (C D : DominantWeightedCopy A w) x, largePartArc A (C.part h) (D.part h) → role C x = .omit → role D x = .big →
    ∀ y, role C y = .right ↔ role D y = .right

theorem dominant_big_eq_of_same_others (C D : DominantWeightedCopy A w) (h : Fin q)
    (same : ∀ i, i ≠ h → C.part i = D.part i)
    (rigid : C.eligiblePool h = C.part h) : C.part h = D.part h := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [C.size,D.size])
  intro x hx
  rw [← rigid,C.mem_eligiblePool h x]
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨j,ne,hj⟩ := C.mem_fixedWithout.mp hm
    exact ne (D.unique_part (same j ne ▸ hj) hx)
  · intro j ne y hy
    exact ⟨D.cross h j ne.symm x hx y (same j ne ▸ hy),
      D.cross j h ne y (same j ne ▸ hy) x hx⟩

omit [DecidableEq V] in
private theorem dominant_finite_copies :
    Finite (DominantWeightedCopy A w) :=
  Finite.of_injective (fun C : DominantWeightedCopy A w => C.part) (by
    intro C D e
    cases C
    cases D
    cases e
    rfl)

/-- Once the ranking module supplies the pair flow, the dominance
contradiction is a literal consequence of saturation core rules. -/
theorem transitive_dominant_core_of_flow (hA : Oriented A)
    (h : Fin q) (maxi : ∀ i, w i ≤ w h)
    (rules : GeneralWeightedCoreRules A (TransArc q) w)
    (initial : Nonempty (DominantWeightedCopy A w))
    (large : (∑ j, w j)+2 ≤ Fintype.card V)
    (role : DominantWeightedCopy A w → V → LargeRole)
    (r : DominantRoleSpec h role) (p : DominantPairFlow h role) : False := by
  let : Finite (DominantWeightedCopy A w) := dominant_finite_copies
  let : Nonempty (DominantWeightedCopy A w) := initial
  have hc : Complete (TransArc q) := (transArc_tournament q).2
  have free (C : DominantWeightedCopy A w) : OmissionIndependent A (role C) := by
    refine ⟨?_⟩
    intro x y hx hy arc
    exact rules.outside C x ((r.omit_role C x).mp hx) y ((r.omit_role C y).mp hy)
      (Or.inl arc)
  have cross (C : DominantWeightedCopy A w) (x y : V)
      (hy : (role C x = .left ∧ role C y = .big) ∨
         (role C x = .big ∧ role C y = .right)) : A x y := by
    rcases hy with ⟨hl,hb⟩|⟨hb,hr⟩
    · obtain ⟨i,hi,hx⟩ := (r.left C x).mp hl
      exact (C.cross i h (ne_of_lt hi) x hx y ((r.big C y).mpr hb)).mpr hi
    · obtain ⟨i,hi,hy⟩ := (r.right C y).mp hr
      exact (C.cross h i (ne_of_lt hi) x ((r.big C x).mpr hb) y hy).mpr hi
  have rigid (C : DominantWeightedCopy A w) (x : V)
      (om : role C x = .omit)
      (l : ∀ y, role C y = .left → A y x)
      (rr : ∀ y, role C y = .right → A x y) : False := by
    have pool := C.max_completion_rigid rules hc h maxi large
    have mem : x ∈ C.eligiblePool h := by
      refine (C.mem_eligiblePool h x).mpr ⟨?_,?_⟩
      · intro hx
        exact (r.omit_role C x).mp om (Finset.mem_sdiff.mp hx).1
      · intro i ne y hy
        rcases lt_or_gt_of_ne ne with hi|hi
        · have d : A y x := l y ((r.left C y).mpr ⟨i,hi,hy⟩)
          have dn := hA.2 y x d
          exact ⟨⟨fun u => (dn u).elim,fun u => ((not_lt_of_ge hi.le) u).elim⟩,
            ⟨fun _ => hi,fun _ => d⟩⟩
        · have d : A x y := rr y ((r.right C y).mpr ⟨i,hi,hy⟩)
          have dn := hA.2 x y d
          exact ⟨⟨fun _ => hi,fun _ => d⟩,
            ⟨fun u => (dn u).elim,fun u => ((not_lt_of_ge hi.le) u).elim⟩⟩
    rw [pool] at mem
    exact (r.omit_role C x).mp om (C.part_subset h mem)
  have avoid (x : V) : ∃ C, role C x = .omit := by
    obtain ⟨C,hx⟩ := rules.avoid x
    exact ⟨C,(r.omit_role C x).mpr hx⟩
  exact dominant_families_impossible hA (fun C => C.part h) role r.big
    (fun C D => (C.size h).trans (D.size h).symm) p.small free cross
    p.direction p.flow p.lose p.gain rigid avoid

/-- Minimal one-way record matching the rank comparison output. -/
structure DominantOneWay (h : Fin q)
    (role : DominantWeightedCopy A w → V → LargeRole)
    (C D : DominantWeightedCopy A w) : Prop where
  direction : largePartArc A (C.part h) (D.part h)
  flow : OnArc A (role C) (role D)
  small : (C.part h \ D.part h).card < (C.part h).card
  lose : ∀ x, role C x = .big → role D x = .omit →
    ∀ y, role C y = .left ↔ role D y = .left
  gain : ∀ x, role C x = .omit → role D x = .big →
    ∀ y, role C y = .right ↔ role D y = .right

omit [Fintype V] in
theorem dominant_pair_flow_of_rank_output (hA : Oriented A)
    (h : Fin q) (pos : 0 < w h) (role : DominantWeightedCopy A w → V → LargeRole)
    (cmp : ∀ C D, C.part h ≠ D.part h →
      DominantOneWay h role C D ∨ DominantOneWay h role D C) :
    DominantPairFlow h role := by
  classical
  have mass (C D : DominantWeightedCopy A w) : (C.part h).card = (D.part h).card :=
    (C.size h).trans (D.size h).symm
  have get (C D : DominantWeightedCopy A w) (a : largePartArc A (C.part h) (D.part h)) :
      DominantOneWay h role C D := by
    rcases cmp C D a.1 with h|h
    · exact h
    · exact (largePartArc_asymm hA (mass C D) a h.direction).elim
  refine ⟨?_,?_,fun C D h => (get C D h).flow,
    fun C D x h => (get C D h).lose x,fun C D x h => (get C D h).gain x⟩
  · intro C D
    by_cases same : C.part h = D.part h
    · rw [same,Finset.sdiff_self,Finset.card_empty,D.size]
      exact pos
    · rcases cmp C D same with t|t
      · exact t.small
      · have d₁ := Finset.card_sdiff_add_card_inter (C.part h) (D.part h)
        have d₂ := Finset.card_sdiff_add_card_inter (D.part h) (C.part h)
        rw [Finset.inter_comm] at d₂
        have eq := mass C D
        have sm := t.small
        omega
  · intro C D ne
    exact (cmp C D ne).imp (fun h => h.direction) (fun h => h.direction)

end OrientedBlowup
