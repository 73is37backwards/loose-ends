module

public import problems.oriented_double_weight_saturation.lean.literal
public import problems.oriented_tournament_blowup_saturation.lean.transitive_literal

/-! Literal avoidance for positive weighted transitive patterns.
Choosing the direction of the arc to an isolate handles star patterns. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [DecidableEq V] [Fintype I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

namespace WeightedCopy

omit [DecidableEq V] [Fintype I] in
theorem general_adj_of_classes (C : WeightedCopy A Q w) (hQ : Complete Q)
    {i j : I} (ne : i ≠ j) {x y : V} (hx : x ∈ C.part i) (hy : y ∈ C.part j) :
    Adj A x y := by
  rcases hQ i j ne with e|e
  · exact Or.inl ((C.cross i j ne _ hx _ hy).mpr e)
  · exact Or.inr ((C.cross j i ne.symm _ hy _ hx).mpr e)

theorem weight_two_parts_le (C : WeightedCopy A Q w) {i j : I} (ne : i ≠ j) :
    w i + w j ≤ ∑ k, w k := by
  classical
  have B : C.part i ∪ C.part j ⊆ C.carrier := Finset.union_subset (C.part_subset i) (C.part_subset j)
  have hc := Finset.card_le_card B
  rwa [Finset.card_union_of_disjoint (C.disjoint i j ne),C.size,C.size,C.carrier_size] at hc

/-- If a vertex of a copy has only one possible host neighbor, all other
parts together are a singleton. This does not assume an induced copy. -/
theorem singleton_other_parts [Nontrivial I] (C : WeightedCopy A Q w) (hQ : Complete Q)
    (hw : ∀ i, 0 < w i) {i : I} {x b : V} (hx : x ∈ C.part i)
    (single : ∀ y, Adj A x y → y=b) :
    w i+1 = (∑ k, w k) ∧ ∀ j, j ≠ i → b ∈ C.part j := by
  classical
  have next (j : I) (ne : j ≠ i) : b ∈ C.part j := by
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j : 0 < (C.part j).card)
    exact (single y (C.general_adj_of_classes hQ ne.symm hx hy)) ▸ hy
  obtain ⟨j,hj⟩ := exists_ne i
  have only : C.carrier \ C.part i = {b} := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨hyC,hyi⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨k,hk⟩ := C.mem_carrier.mp hyC
      have ne : i ≠ k := fun e => hyi (e.symm ▸ hk)
      exact Finset.mem_singleton.mpr (single y (C.general_adj_of_classes hQ ne hx hk))
    · intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact Finset.mem_sdiff.mpr ⟨C.part_subset j (next j hj),
        fun h => hj (C.unique_part (next j hj) h)⟩
  have e := congrArg Finset.card only
  rw [Finset.card_sdiff_of_subset (C.part_subset i),C.carrier_size,C.size,Finset.card_singleton] at e
  exact ⟨by omega,next⟩

theorem positive_member_active [Nontrivial I] (C : WeightedCopy A Q w)
    (hQ : Complete Q) (hw : ∀ i, 0 < w i) {x : V} (hx : x ∈ C.carrier) :
    ∃ y, Adj A x y := by
  obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j : 0 < (C.part j).card)
  exact ⟨y,C.general_adj_of_classes hQ hj.symm hi hy⟩

def positivePartToActive [Nontrivial I] (C : WeightedCopy A Q w)
    (hQ : Complete Q) (hw : ∀ i, 0 < w i) (i : I) : ↥(C.part i) ↪ Active A :=
  ⟨fun x => ⟨x.1,C.positive_member_active hQ hw (C.part_subset i x.2)⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : Active A => z.1) h)⟩

theorem mem_positive_active_part [Nontrivial I] (C : WeightedCopy A Q w)
    (hQ : Complete Q) (hw : ∀ i, 0 < w i) (i : I) (x : Active A) :
    x ∈ (C.part i).attach.map (C.positivePartToActive hQ hw i) ↔ x.val ∈ C.part i := by
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
    exact a.2
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x.val,hx⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩

def positiveRestrictActive [Nontrivial I] (C : WeightedCopy A Q w)
    (hQ : Complete Q) (hw : ∀ i, 0 < w i) : WeightedCopy (activeArc A) Q w where
  part i := (C.part i).attach.map (C.positivePartToActive hQ hw i)
  size i := by rw [Finset.card_map,Finset.card_attach,C.size]
  disjoint i j ne := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact ne (C.unique_part ((C.mem_positive_active_part hQ hw i x).mp hx)
      ((C.mem_positive_active_part hQ hw j x).mp hy))
  cross i j ne x hx y hy := C.cross i j ne x.1 ((C.mem_positive_active_part hQ hw i x).mp hx)
    y.1 ((C.mem_positive_active_part hQ hw j y).mp hy)

theorem mem_positiveRestrictActive [Nontrivial I] (C : WeightedCopy A Q w)
    (hQ : Complete Q) (hw : ∀ i, 0 < w i) {x : Active A} :
    x ∈ (C.positiveRestrictActive hQ hw).carrier ↔ x.val ∈ C.carrier := by
  rw [mem_carrier,mem_carrier]
  exact exists_congr (fun i => C.mem_positive_active_part hQ hw i x)

end WeightedCopy

private theorem weighted_avoid_from_insert {a b : V}
    (sat : GeneralWeightedLiteralSat A Q w) (ne : a ≠ b) (missing : ¬ Adj A a b)
    (block : ∀ C : WeightedCopy (Insert A a b) Q w, a ∉ C.carrier ∨ b ∉ C.carrier) :
    ∃ C : WeightedCopy A Q w, a ∉ C.carrier ∧ b ∉ C.carrier := by
  obtain ⟨C,x,y,hxy,hx,hy⟩ := sat.2 a b ne missing
  let D : WeightedCopy A Q w :=
    ⟨C.part,C.size,C.disjoint,fun i j e x hx y hy =>
      ⟨fun h => (C.cross i j e x hx y hy).mp (Or.inl h),
       fun h => ((C.cross i j e x hx y hy).mpr h).elim id (fun e =>
          ((block C).elim (fun h => h (e.1 ▸ C.part_subset i hx))
            (fun h => h (e.2 ▸ C.part_subset j hy))).elim)⟩⟩
  rcases hxy with h|⟨rfl,rfl⟩
  · exact (sat.1 ⟨D,x,y,h,hx,hy⟩).elim
  · exact ⟨D,hx,hy⟩

omit [DecidableEq V] in
private theorem inserted_from_isolate_neighbor {a b y : V}
    (ha : Isolated A a) (ab : a ≠ b) (hy : Adj (Insert A a b) a y) : y=b := by
  rcases hy with (h|⟨_,e⟩)|(h|⟨_,e⟩)
  · exact (ha y (Or.inl h)).elim
  · exact e
  · exact (ha y (Or.inr h)).elim
  · exact (ab e).elim

omit [DecidableEq V] in
private theorem inserted_into_isolate_neighbor {a b y : V}
    (ha : Isolated A a) (ab : a ≠ b) (hy : Adj (Insert A b a) a y) : y=b := by
  rcases hy with (h|⟨e,_⟩)|(h|⟨e,_⟩)
  · exact (ha y (Or.inl h)).elim
  · exact (ab e).elim
  · exact (ha y (Or.inr h)).elim
  · exact e

end OrientedBlowup

namespace OrientedBlowup

variable {V : Type*} [DecidableEq V] {A : V → V → Prop}
variable {q : ℕ} {w : Fin q → ℕ}

/-- An avoiding copy is forced also for directed stars: the chosen
orientation excludes a degree-one image of an isolated vertex. -/
theorem transitive_weighted_avoid_of_isolate (hq : 2 ≤ q)
    (hw : ∀ i, 0 < w i) (large : 3 ≤ ∑ i,w i)
    (sat : GeneralWeightedLiteralSat A (TransArc q) w)
    {a b : V} (ab : a ≠ b) (ha : Isolated A a) :
    ∃ C : WeightedCopy A (TransArc q) w, a ∉ C.carrier ∧ b ∉ C.carrier := by
  classical
  let : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hQ := (transArc_tournament q).2
  by_cases out : ∃ i j : Fin q, TransArc q i j ∧ w i+1 = (∑ k,w k)
  · obtain ⟨i₀,j₀,io,wi₀⟩ := out
    have avoidance := weighted_avoid_from_insert sat ab.symm
      (fun h => ha b h.symm) (a := b) (b := a) ?_
    · obtain ⟨C,hb,ha⟩ := avoidance
      exact ⟨C,ha,hb⟩
    · intro C
      right
      intro hx
      obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
      obtain ⟨wi,next⟩ := C.singleton_other_parts hQ hw hi
        (fun _ h => inserted_into_isolate_neighbor ha ab h)
      have ei : i = i₀ := by
        by_contra hn
        have h := C.weight_two_parts_le hn
        omega
      have ni : i ≠ j₀ := ei.symm ▸ (ne_of_lt io : i₀ ≠ j₀)
      have directed := (C.cross _ _ ni _ hi _ (next j₀ ni.symm)).mpr
        (ei.symm ▸ io)
      rcases directed with h|⟨h,_⟩
      · exact ha b (Or.inl h)
      · exact ab h
  · refine weighted_avoid_from_insert sat ab (ha b) (fun C => Or.inl ?_)
    intro hx
    obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
    obtain ⟨wi,next⟩ := C.singleton_other_parts hQ hw hi
      (fun _ h => inserted_from_isolate_neighbor ha ab h)
    obtain ⟨j,ne⟩ := exists_ne i
    exact out ⟨i,j,(C.cross _ _ ne.symm _ hi _ (next j ne)).mp (Or.inr ⟨rfl,rfl⟩),wi⟩

theorem transitive_weighted_core_rules (hq : 2 ≤ q) (hw : ∀ i, 0 < w i)
    (large : 3 ≤ ∑ i,w i) (sat : GeneralWeightedLiteralSat A (TransArc q) w)
    {a b : V} (ab : a ≠ b) (ha : Isolated A a) (_hb : Isolated A b) :
    Nonempty (WeightedCopy (activeArc A) (TransArc q) w) ∧
      GeneralWeightedCoreRules (activeArc A) (TransArc q) w := by
  let : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hQ := (transArc_tournament q).2
  obtain ⟨C,_,_⟩ := transitive_weighted_avoid_of_isolate hq hw large sat ab ha
  refine ⟨⟨C.positiveRestrictActive hQ hw⟩,⟨?_,?_,?_⟩⟩
  · intro D x hx y hy hxy
    let E := D.generalMapWeighted (edgeInclusion A) (fun _ _ => Iff.rfl)
    have hx' : x.1 ∉ E.carrier := fun h' => hx ((D.mem_generalMapWeighted_carrier
      (edgeInclusion A) (fun _ _ => Iff.rfl)).mp h')
    have hy' : y.1 ∉ E.carrier := fun h' => hy ((D.mem_generalMapWeighted_carrier
      (edgeInclusion A) (fun _ _ => Iff.rfl)).mp h')
    exact hxy.elim (fun h' => sat.1 ⟨E,x.1,y.1,h',hx',hy'⟩)
      (fun h' => sat.1 ⟨E,y.1,x.1,h',hy',hx'⟩)
  · intro x
    have ne : a ≠ x.1 := by
      intro e
      obtain ⟨y,hy⟩ := x.2
      exact ha y (e.symm ▸ hy)
    obtain ⟨D,_,hx⟩ := transitive_weighted_avoid_of_isolate hq hw large sat ne ha
    exact ⟨D.positiveRestrictActive hQ hw,
      fun h' => hx ((D.mem_positiveRestrictActive hQ hw).mp h')⟩
  · intro x
    obtain ⟨y,hy⟩ := x.2
    exact ⟨⟨y,x.1,hy.symm⟩,hy⟩

end OrientedBlowup

#print axioms OrientedBlowup.transitive_weighted_avoid_of_isolate
#print axioms OrientedBlowup.transitive_weighted_core_rules
