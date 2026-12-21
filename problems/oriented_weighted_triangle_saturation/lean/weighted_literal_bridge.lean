module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_core_rules

@[expose] public section

namespace OrientedBlowup

variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {A : V → V → Prop} {B : U → U → Prop} {w : Fin 3 → ℕ}

def WeightedTrianglePlusCopy (A : V → V → Prop) (w : Fin 3 → ℕ) : Prop :=
  ∃ C : WeightedCopy A triangleArc w, ∃ u v, A u v ∧ u ∉ C.carrier ∧ v ∉ C.carrier

def WeightedTriangleLiteralSat (A : V → V → Prop) (w : Fin 3 → ℕ) : Prop :=
  ¬ WeightedTrianglePlusCopy A w ∧
    ∀ a b, a ≠ b → ¬ Adj A a b → WeightedTrianglePlusCopy (Insert A a b) w

theorem WeightedCopy.two_neighbors_weighted_triangle (C : WeightedCopy A triangleArc w)
    (hw : ∀ i, 2 ≤ w i) {x : V} (hx : x ∈ C.carrier) :
    ∃ y z, y ≠ z ∧ Adj A x y ∧ Adj A x z := by
  obtain ⟨i, hi⟩ := C.mem_carrier.mp hx
  obtain ⟨j, hji⟩ := exists_ne i
  have hh : 1 < (C.part j).card := by rw [C.size]; exact hw j
  obtain ⟨y, hy, z, hz, hne⟩ := Finset.one_lt_card.mp hh
  have adj (a : V) (ha : a ∈ C.part j) : Adj A x a := by
    rcases triangleArc_complete i j hji.symm with h | h
    · exact Or.inl (C.arc_of_triangle_parts hi ha h)
    · exact Or.inr (C.arc_of_triangle_parts ha hi h)
  exact ⟨y, z, hne, adj y hy, adj z hz⟩

theorem weighted_insert_old_copy (hw : ∀ i, 2 ≤ w i)
    (h : WeightedTriangleLiteralSat A w) {a b : V} (hn : a ≠ b) (ha : Isolated A a) :
    ∃ C : WeightedCopy A triangleArc w, a ∉ C.carrier ∧ b ∉ C.carrier := by
  obtain ⟨C,u,v,huv,hu,hv⟩ := h.2 a b hn (ha b)
  have han : a ∉ C.carrier := by
    intro hac
    obtain ⟨y,z,hyz,hy,hz⟩ := C.two_neighbors_weighted_triangle hw hac
    have only (q : V) (hq : Adj (Insert A a b) a q) : q = b := by
      rcases hq with (h'|⟨_,h'⟩)|(h'|⟨_,h'⟩)
      · exact (ha q (Or.inl h')).elim
      · exact h'
      · exact (ha q (Or.inr h')).elim
      · exact (hn h').elim
    exact hyz ((only y hy).trans (only z hz).symm)
  let D : WeightedCopy A triangleArc w :=
    ⟨C.part,C.size,C.disjoint,fun i j e x hx y hy =>
      ⟨fun h => (C.cross i j e x hx y hy).mp (Or.inl h),
       fun h => ((C.cross i j e x hx y hy).mpr h).elim id
        (fun h => (han (h.1 ▸ C.mem_carrier.mpr ⟨i,hx⟩)).elim)⟩⟩
  rcases huv with h'|⟨rfl,rfl⟩
  · exact (h.1 ⟨D,u,v,h',hu,hv⟩).elim
  · exact ⟨D,han,hv⟩

namespace WeightedCopy

variable {Q : Fin 3 → Fin 3 → Prop}

def mapWeighted (C : WeightedCopy A Q w) (e : V ↪ U)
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

theorem mem_mapWeighted_carrier (C : WeightedCopy A Q w) (e : V ↪ U)
    (he : ∀ x y, A x y ↔ B (e x) (e y)) {y : V} :
    e y ∈ (C.mapWeighted e he).carrier ↔ y ∈ C.carrier := by
  rw [mem_carrier, mem_carrier]
  simp [mapWeighted]

theorem member_active (C : WeightedCopy A triangleArc w) (hw : ∀ i, 2 ≤ w i)
    {x : V} (hx : x ∈ C.carrier) : ∃ y, Adj A x y := by
  obtain ⟨y, _, _, hy, _⟩ := C.two_neighbors_weighted_triangle hw hx
  exact ⟨y, hy⟩

def partToActive (C : WeightedCopy A triangleArc w) (hw : ∀ i, 2 ≤ w i) (i : Fin 3) :
    (↑(C.part i) : Type _) ↪ Active A :=
  ⟨fun x => ⟨x.1, C.member_active hw (C.part_subset i x.2)⟩,
    fun _x _y h => Subtype.ext (congrArg (fun z : Active A => z.val) h)⟩

theorem mem_active_part (C : WeightedCopy A triangleArc w) (hw : ∀ i, 2 ≤ w i)
    (i : Fin 3) (x : Active A) :
    x ∈ (C.part i).attach.map (C.partToActive hw i) ↔ x.val ∈ C.part i := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact a.2
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x.val, hx⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

def restrictActive (C : WeightedCopy A triangleArc w) (hw : ∀ i, 2 ≤ w i) :
    WeightedCopy (activeArc A) triangleArc w where
  part i := (C.part i).attach.map (C.partToActive hw i)
  size i := by rw [Finset.card_map, Finset.card_attach, C.size]
  disjoint i j neq := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact neq (C.unique_part ((C.mem_active_part hw i x).mp hx) ((C.mem_active_part hw j x).mp hy))
  cross i j neq x hx y hy :=
    C.cross i j neq x.val ((C.mem_active_part hw i x).mp hx) y.val ((C.mem_active_part hw j y).mp hy)

theorem mem_restrictActive_carrier (C : WeightedCopy A triangleArc w)
    (hw : ∀ i, 2 ≤ w i) {x : Active A} :
    x ∈ (C.restrictActive hw).carrier ↔ x.val ∈ C.carrier := by
  rw [mem_carrier, mem_carrier]
  exact exists_congr (fun i => C.mem_active_part hw i x)

end WeightedCopy

theorem weighted_sat_core_rules (hw : ∀ i, 2 ≤ w i) (h : WeightedTriangleLiteralSat A w)
    {a b : V} (hab : a ≠ b) (ha : Isolated A a) (_hb : Isolated A b) :
    Nonempty (WeightedCopy (activeArc A) triangleArc w) ∧ WeightedTriangleCoreRules (activeArc A) w := by
  obtain ⟨C,_,_⟩ := weighted_insert_old_copy hw h hab ha
  refine ⟨⟨C.restrictActive hw⟩, ⟨?_,?_,?_⟩⟩
  · intro D x hx y hy hxy
    let E := D.mapWeighted (edgeInclusion A) (fun _ _ => Iff.rfl)
    have hx' : x.1 ∉ E.carrier := fun h' => hx ((D.mem_mapWeighted_carrier
      (edgeInclusion A) (fun _ _ => Iff.rfl)).mp h')
    have hy' : y.1 ∉ E.carrier := fun h' => hy ((D.mem_mapWeighted_carrier
      (edgeInclusion A) (fun _ _ => Iff.rfl)).mp h')
    exact hxy.elim (fun h' => h.1 ⟨E,x.1,y.1,h',hx',hy'⟩)
      (fun h' => h.1 ⟨E,y.1,x.1,h',hy',hx'⟩)
  · intro x
    have ne : a ≠ x.1 := by
      intro e
      obtain ⟨y,hy⟩ := x.2
      exact ha y (e.symm ▸ hy)
    obtain ⟨D,_,hx⟩ := weighted_insert_old_copy hw h ne ha
    exact ⟨D.restrictActive hw, fun h' => hx ((D.mem_restrictActive_carrier hw).mp h')⟩
  · intro x
    obtain ⟨y,hy⟩ := x.2
    exact ⟨⟨y,x.1,hy.symm⟩, hy⟩

theorem weighted_distinct_literal_no_two_isolates (hA : Oriented A)
    (hw : ∀ i, 2 ≤ w i) (hd : Function.Injective w) (sat : WeightedTriangleLiteralSat A w)
    {a b : V} (hab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b) : False := by
  obtain ⟨⟨C⟩, rules⟩ := weighted_sat_core_rules hw sat hab ha hb
  have hor : Oriented (activeArc A) := ⟨fun x => hA.1 x.1, fun x y => hA.2 x.1 y.1⟩
  exact weighted_no_core_distinct hor C rules (fun i => by have := hw i; omega) hd

theorem weighted_equal_literal_no_two_isolates (hA : Oriented A)
    (hw : ∀ i, 2 ≤ w i) {s : ℕ} (same : ∀ i, w i = s) (sat : WeightedTriangleLiteralSat A w)
    {a b : V} (hab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b) : False := by
  obtain ⟨⟨C⟩, rules⟩ := weighted_sat_core_rules hw sat hab ha hb
  have hor : Oriented (activeArc A) := ⟨fun x => hA.1 x.1, fun x y => hA.2 x.1 y.1⟩
  exact weighted_no_core_equal hor C rules (fun i => by have := hw i; omega) same

theorem weighted_distinct_literal_linear_lower [Fintype V] (hA : Oriented A)
    (hw : ∀ i, 2 ≤ w i) (hd : Function.Injective w) (sat : WeightedTriangleLiteralSat A w) :
    Fintype.card V ≤ 2*(arcs A).card+1 := by
  by_contra hn
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  exact weighted_distinct_literal_no_two_isolates hA hw hd sat hab ha hb

theorem weighted_equal_literal_linear_lower [Fintype V] (hA : Oriented A)
    (hw : ∀ i, 2 ≤ w i) {s : ℕ} (same : ∀ i, w i = s) (sat : WeightedTriangleLiteralSat A w) :
    Fintype.card V ≤ 2*(arcs A).card+1 := by
  by_contra hn
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  exact weighted_equal_literal_no_two_isolates hA hw same sat hab ha hb

end OrientedBlowup


