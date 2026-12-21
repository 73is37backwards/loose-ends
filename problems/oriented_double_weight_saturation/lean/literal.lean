module

public import problems.oriented_double_weight_saturation.lean.core

/-! Literal weighted saturation and the reduction to the active graph. -/

@[expose] public section

namespace OrientedBlowup

variable {V U I : Type*} [DecidableEq V] [DecidableEq U] [Fintype I]
variable {A : V → V → Prop} {B : U → U → Prop} {Q : I → I → Prop} {w : I → ℕ}

def GeneralWeightedPlusCopy (A : V → V → Prop) (Q : I → I → Prop) (w : I → ℕ) : Prop :=
  ∃ C : WeightedCopy A Q w, ∃ u v, A u v ∧ u ∉ C.carrier ∧ v ∉ C.carrier

def GeneralWeightedLiteralSat (A : V → V → Prop) (Q : I → I → Prop) (w : I → ℕ) : Prop :=
  ¬ GeneralWeightedPlusCopy A Q w ∧
    ∀ a b, a ≠ b → ¬ Adj A a b → GeneralWeightedPlusCopy (Insert A a b) Q w

theorem WeightedCopy.general_two_neighbors [Nontrivial I] (C : WeightedCopy A Q w) (hQ : Complete Q)
    (hw : ∀ i, 2 ≤ w i) {x : V} (hx : x ∈ C.carrier) :
    ∃ y z, y ≠ z ∧ Adj A x y ∧ Adj A x z := by
  obtain ⟨i, hi⟩ := C.mem_carrier.mp hx
  obtain ⟨j, hji⟩ := exists_ne i
  have hh : 1 < (C.part j).card := by rw [C.size]; exact hw j
  obtain ⟨y, hy, z, hz, hne⟩ := Finset.one_lt_card.mp hh
  have adj (a : V) (ha : a ∈ C.part j) : Adj A x a := by
    rcases hQ i j hji.symm with h | h
    · exact Or.inl ((C.cross i j hji.symm _ hi _ ha).mpr h)
    · exact Or.inr ((C.cross j i hji _ ha _ hi).mpr h)
  exact ⟨y, z, hne, adj y hy, adj z hz⟩

theorem general_weighted_insert_old_copy [Nontrivial I] (hQ : Complete Q) (hw : ∀ i, 2 ≤ w i)
    (h : GeneralWeightedLiteralSat A Q w) {a b : V} (hn : a ≠ b) (ha : Isolated A a) :
    ∃ C : WeightedCopy A Q w, a ∉ C.carrier ∧ b ∉ C.carrier := by
  obtain ⟨C,u,v,huv,hu,hv⟩ := h.2 a b hn (ha b)
  have han : a ∉ C.carrier := by
    intro hac
    obtain ⟨y,z,hyz,hy,hz⟩ := C.general_two_neighbors hQ hw hac
    have only (q : V) (hq : Adj (Insert A a b) a q) : q = b := by
      rcases hq with (h'|⟨_,h'⟩)|(h'|⟨_,h'⟩)
      · exact (ha q (Or.inl h')).elim
      · exact h'
      · exact (ha q (Or.inr h')).elim
      · exact (hn h').elim
    exact hyz ((only y hy).trans (only z hz).symm)
  let D : WeightedCopy A Q w :=
    ⟨C.part,C.size,C.disjoint,fun i j e x hx y hy =>
      ⟨fun h => (C.cross i j e x hx y hy).mp (Or.inl h),
       fun h => ((C.cross i j e x hx y hy).mpr h).elim id
        (fun h => (han (h.1 ▸ C.mem_carrier.mpr ⟨i,hx⟩)).elim)⟩⟩
  rcases huv with h'|⟨rfl,rfl⟩
  · exact (h.1 ⟨D,u,v,h',hu,hv⟩).elim
  · exact ⟨D,han,hv⟩

namespace WeightedCopy



def generalMapWeighted (C : WeightedCopy A Q w) (e : V ↪ U)
    (he : ∀ x y, A x y ↔ B (e x) (e y)) : WeightedCopy B Q w where
  part i := (C.part i).map e
  size i := (Finset.card_map e).trans (C.size i)
  disjoint i j neq := by
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxi
    obtain ⟨b, hb, eq⟩ := Finset.mem_map.mp hxj
    exact neq (C.unique_part ha (e.injective eq ▸ hb))
  cross i j neq x hx y hy := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact (he a b).symm.trans (C.cross i j neq a ha b hb)

theorem mem_generalMapWeighted_carrier (C : WeightedCopy A Q w) (e : V ↪ U)
    (he : ∀ x y, A x y ↔ B (e x) (e y)) {y : V} :
    e y ∈ (C.generalMapWeighted e he).carrier ↔ y ∈ C.carrier := by
  rw [mem_carrier, mem_carrier]
  simp [generalMapWeighted]

theorem general_member_active [Nontrivial I] (C : WeightedCopy A Q w) (hQ : Complete Q) (hw : ∀ i, 2 ≤ w i)
    {x : V} (hx : x ∈ C.carrier) : ∃ y, Adj A x y := by
  obtain ⟨y, _, _, hy, _⟩ := C.general_two_neighbors hQ hw hx
  exact ⟨y, hy⟩

def generalPartToActive [Nontrivial I] (C : WeightedCopy A Q w) (hQ : Complete Q) (hw : ∀ i, 2 ≤ w i) (i : I) :
    (↑(C.part i) : Type _) ↪ Active A :=
  ⟨fun x => ⟨x.1, C.general_member_active hQ hw (C.part_subset i x.2)⟩,
    fun _x _y h => Subtype.ext (congrArg (fun z : Active A => z.val) h)⟩

theorem mem_general_active_part [Nontrivial I] (C : WeightedCopy A Q w) (hQ : Complete Q) (hw : ∀ i, 2 ≤ w i)
    (i : I) (x : Active A) :
    x ∈ (C.part i).attach.map (C.generalPartToActive hQ hw i) ↔ x.val ∈ C.part i := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact a.2
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x.val, hx⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

def generalRestrictActive [Nontrivial I] (C : WeightedCopy A Q w) (hQ : Complete Q) (hw : ∀ i, 2 ≤ w i) :
    WeightedCopy (activeArc A) Q w where
  part i := (C.part i).attach.map (C.generalPartToActive hQ hw i)
  size i := by rw [Finset.card_map, Finset.card_attach, C.size]
  disjoint i j neq := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact neq (C.unique_part ((C.mem_general_active_part hQ hw i x).mp hx) ((C.mem_general_active_part hQ hw j x).mp hy))
  cross i j neq x hx y hy :=
    C.cross i j neq x.val ((C.mem_general_active_part hQ hw i x).mp hx) y.val ((C.mem_general_active_part hQ hw j y).mp hy)

theorem mem_generalRestrictActive_carrier [Nontrivial I] (C : WeightedCopy A Q w) (hQ : Complete Q)
    (hw : ∀ i, 2 ≤ w i) {x : Active A} :
    x ∈ (C.generalRestrictActive hQ hw).carrier ↔ x.val ∈ C.carrier := by
  rw [mem_carrier, mem_carrier]
  exact exists_congr (fun i => C.mem_general_active_part hQ hw i x)

end WeightedCopy

theorem general_weighted_sat_core_rules [Nontrivial I] (hQ : Complete Q) (hw : ∀ i, 2 ≤ w i) (h : GeneralWeightedLiteralSat A Q w)
    {a b : V} (hab : a ≠ b) (ha : Isolated A a) (_hb : Isolated A b) :
    Nonempty (WeightedCopy (activeArc A) Q w) ∧ GeneralWeightedCoreRules (activeArc A) Q w := by
  obtain ⟨C,_,_⟩ := general_weighted_insert_old_copy hQ hw h hab ha
  refine ⟨⟨C.generalRestrictActive hQ hw⟩, ⟨?_,?_,?_⟩⟩
  · intro D x hx y hy hxy
    let E := D.generalMapWeighted (edgeInclusion A) (fun _ _ => Iff.rfl)
    have hx' : x.1 ∉ E.carrier := fun h' => hx ((D.mem_generalMapWeighted_carrier
      (edgeInclusion A) (fun _ _ => Iff.rfl)).mp h')
    have hy' : y.1 ∉ E.carrier := fun h' => hy ((D.mem_generalMapWeighted_carrier
      (edgeInclusion A) (fun _ _ => Iff.rfl)).mp h')
    exact hxy.elim (fun h' => h.1 ⟨E,x.1,y.1,h',hx',hy'⟩)
      (fun h' => h.1 ⟨E,y.1,x.1,h',hy',hx'⟩)
  · intro x
    have ne : a ≠ x.1 := by
      intro e
      obtain ⟨y,hy⟩ := x.2
      exact ha y (e.symm ▸ hy)
    obtain ⟨D,_,hx⟩ := general_weighted_insert_old_copy hQ hw h ne ha
    exact ⟨D.generalRestrictActive hQ hw, fun h' => hx ((D.mem_generalRestrictActive_carrier hQ hw).mp h')⟩
  · intro x
    obtain ⟨y,hy⟩ := x.2
    exact ⟨⟨y,x.1,hy.symm⟩, hy⟩


end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}

theorem oneDouble_sat_count_of_two_isolates (h : I) (hQ : Tournament Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (hu : 2 ≤ u) (hA : Oriented A)
    (sat : GeneralWeightedLiteralSat A Q (oneDoubleWeight h u))
    {a b : V} (hab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b) :
    (arcs A).card = (Fintype.card I+2).choose 2*u^2 := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card I)
  have hw (i : I) : 2 ≤ oneDoubleWeight h u i := by
    unfold oneDoubleWeight
    split <;> omega
  obtain ⟨⟨C⟩,rules⟩ := general_weighted_sat_core_rules hQ.2 hw sat hab ha hb
  have oriented : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  rw [← arc_count_active A]
  exact oneDouble_literal_core_count h hQ.2 hp hq (by omega) oriented rules C

theorem oneDouble_sat_arc_lower (h : I) (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 2 ≤ u) (hA : Oriented A)
    (sat : GeneralWeightedLiteralSat A Q (oneDoubleWeight h u))
    (large : 2*((Fintype.card I+2).choose 2*u^2)+2 ≤ Fintype.card V) :
    (Fintype.card I+2).choose 2*u^2 ≤ (arcs A).card := by
  by_contra hn
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  exact hn ((oneDouble_sat_count_of_two_isolates h hQ hp hq hu hA sat hab ha hb).ge)

end OrientedBlowup
