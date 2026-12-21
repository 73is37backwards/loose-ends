module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_literal_bridge

@[expose] public section

namespace OrientedBlowup

variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {A : V → V → Prop} {B : U → U → Prop} {w : Fin 3 → ℕ}

theorem weighted_plus_relabel (e : V ≃ U) :
    WeightedTrianglePlusCopy (relabel e A) w ↔ WeightedTrianglePlusCopy A w := by
  constructor
  · rintro ⟨C,x,y,hxy,hx,hy⟩
    have hh : ∀ a b, relabel e A a b ↔ A (e.symm a) (e.symm b) := fun _ _ => Iff.rfl
    exact ⟨C.mapWeighted e.symm.toEmbedding hh,e.symm x,e.symm y,hxy,
      fun h => hx ((C.mem_mapWeighted_carrier e.symm.toEmbedding hh).mp h),
      fun h => hy ((C.mem_mapWeighted_carrier e.symm.toEmbedding hh).mp h)⟩
  · rintro ⟨C,x,y,hxy,hx,hy⟩
    have hh : ∀ a b, A a b ↔ relabel e A (e a) (e b) := by
      intro a b
      simp [relabel]
    exact ⟨C.mapWeighted e.toEmbedding hh,e x,e y,(hh x y).mp hxy,
      fun h => hx ((C.mem_mapWeighted_carrier e.toEmbedding hh).mp h),
      fun h => hy ((C.mem_mapWeighted_carrier e.toEmbedding hh).mp h)⟩

theorem weighted_relabel_sat (e : V ≃ U) (h : WeightedTriangleLiteralSat A w) :
    WeightedTriangleLiteralSat (relabel e A) w := by
  refine ⟨fun h' => h.1 ((weighted_plus_relabel e).mp h'),?_⟩
  intro x y he hn
  have inserted : Insert (relabel e A) x y =
      relabel e (Insert A (e.symm x) (e.symm y)) := by
    funext a b
    exact propext (by simp [Insert,relabel])
  rw [inserted, weighted_plus_relabel]
  exact h.2 _ _ (fun h => he (e.symm.injective h)) hn

variable {B' : V → V → Prop}

omit [DecidableEq V] in
def WeightedCopy.enlarge_weighted (C : WeightedCopy A triangleArc w)
    (hsub : ∀ x y, A x y → B' x y) (hB : Oriented B') : WeightedCopy B' triangleArc w where
  part := C.part
  size := C.size
  disjoint := C.disjoint
  cross i j hn a ha b hb := by
    constructor
    · intro hab
      rcases triangleArc_complete i j hn with he | he
      · exact he
      · exact (hB.2 a b hab (hsub b a (C.arc_of_triangle_parts hb ha he))).elim
    · intro he
      exact hsub a b (C.arc_of_triangle_parts ha hb he)

variable [Fintype V]

/-- A fixed weighted pattern copy supplies saturation for every addition
away from its support. Maximize the allowed arcs incident to that support. -/
theorem weighted_greedy_max_extension (C : WeightedCopy A triangleArc w)
    (hA : Oriented A) (hf : ¬ WeightedTrianglePlusCopy A w)
    (touchA : ∀ x y, A x y → x ∈ C.carrier ∨ y ∈ C.carrier) :
    ∃ B : V → V → Prop, Oriented B ∧ WeightedTriangleLiteralSat B w ∧
      (arcs B).card ≤ 2*(∑ i, w i)*Fintype.card V := by
  classical
  let touch (a b : V) := a ∈ C.carrier ∨ b ∈ C.carrier
  let candidates : Set (V → V → Prop) :=
    {B | Oriented B ∧ ¬ WeightedTrianglePlusCopy B w ∧
         (∀ a b, A a b → B a b) ∧ (∀ a b, B a b → touch a b)}
  have init : A ∈ candidates := ⟨hA,hf,fun _ _ h => h,touchA⟩
  obtain ⟨B,hBmax⟩ := (Set.toFinite candidates).exists_maximalFor
    (fun B => (arcs B).card) candidates ⟨A,init⟩
  obtain ⟨hB,hfree,hbase,htouch⟩ := hBmax.1
  refine ⟨B,hB,⟨hfree,?_⟩,?_⟩
  · intro x y he hn
    by_cases hxy : touch x y
    · by_contra hp
      let D := Insert B x y
      have hm : D ∈ candidates := by
        refine ⟨insert_oriented hB he hn,hp,fun a b ha => Or.inl (hbase a b ha),?_⟩
        intro a b hb
        rcases hb with hb | ⟨rfl,rfl⟩
        · exact htouch a b hb
        · exact hxy
      have le : arcs B ⊆ arcs D := fun p hp => mem_arcs.mpr (Or.inl (mem_arcs.mp hp))
      have strict : arcs B ⊂ arcs D := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨le,fun e => hn (Or.inl (mem_arcs.mp (e.symm ▸
          (mem_arcs.mpr (Or.inr ⟨rfl,rfl⟩) : (x,y) ∈ arcs D))))⟩
      exact (not_le_of_gt (Finset.card_lt_card strict)) (hBmax.2 hm (Finset.card_le_card le))
    · let D := Insert B x y
      let E := C.enlarge_weighted (B' := D) (fun a b h' => Or.inl (hbase a b h'))
        (insert_oriented hB he hn)
      exact ⟨E,x,y,Or.inr ⟨rfl,rfl⟩, (fun h => hxy (Or.inl h)), (fun h => hxy (Or.inr h))⟩
  · let U := C.carrier.product (Finset.univ : Finset V)
    let Z := (Finset.univ : Finset V).product C.carrier
    have incl : arcs B ⊆ U ∪ Z := by
      rintro ⟨a,b⟩ hab
      rcases htouch a b (mem_arcs.mp hab) with ha | hb
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩))
    have hh := (Finset.card_le_card incl).trans (Finset.card_union_le U Z)
    rw [two_mul, Nat.add_mul]
    simpa [U, Z, C.carrier_size, Nat.mul_comm] using hh

abbrev WeightedPoints (w : Fin 3 → ℕ) := Σ i : Fin 3, Fin (w i)

def weightedInitialArc (w : Fin 3 → ℕ) (X : Type*) :
    WeightedPoints w ⊕ X → WeightedPoints w ⊕ X → Prop
  | .inl a, .inl b => triangleArc a.1 b.1
  | _, _ => False

theorem weightedInitial_oriented (w : Fin 3 → ℕ) (X : Type*) :
    Oriented (weightedInitialArc w X) := by
  constructor
  · rintro (a|a)
    · exact triangleArc_irrefl a.1
    · exact id
  · rintro (a|a) (b|b)
    · exact triangleArc_asymm a.1 b.1
    · exact False.elim
    · exact False.elim
    · exact False.elim

def weightedPlace (w : Fin 3 → ℕ) (X : Type*) (i : Fin 3) : Fin (w i) ↪ WeightedPoints w ⊕ X :=
  ⟨fun p => .inl ⟨i,p⟩, fun _a _b h => (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2.eq⟩

def weightedInitialCopy (w : Fin 3 → ℕ) (X : Type*) [DecidableEq X] :
    WeightedCopy (weightedInitialArc w X) triangleArc w where
  part i := Finset.univ.map (weightedPlace w X i)
  size i := by simp
  disjoint i j hn := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,h⟩ := Finset.mem_map.mp hy
    exact hn (congrArg Sigma.fst (Sum.inl.inj h.symm))
  cross i j ne x hx y hy := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    exact Iff.rfl

theorem mem_weightedInitialCopy_left (w : Fin 3 → ℕ) (X : Type*) [DecidableEq X] (x : WeightedPoints w) :
    Sum.inl x ∈ (weightedInitialCopy w X).carrier := by
  rcases x with ⟨i, p⟩
  exact (weightedInitialCopy w X).mem_carrier.mpr
    ⟨i,Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩

theorem weighted_initial_no_plus (w : Fin 3 → ℕ) (X : Type*) [DecidableEq X] (hw : ∀ i, 2 ≤ w i) :
    ¬ WeightedTrianglePlusCopy (weightedInitialArc w X) w := by
  classical
  rintro ⟨C,x,y,hxy,hx,hy⟩
  let core : Finset (WeightedPoints w ⊕ X) := Finset.univ.map Function.Embedding.inl
  have incl : C.carrier ⊆ core := by
    rintro (a|a) ha
    · exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    · obtain ⟨b, hb⟩ := C.member_active hw ha
      cases b <;> exact (hb.elim id id : False).elim
  have eq : C.carrier = core := Finset.eq_of_subset_of_card_le incl
    (by simp [core, C.carrier_size, WeightedPoints, Fintype.card_sigma])
  rcases x with (a|a) <;> rcases y with (b|b)
  · exact hx (eq.symm ▸ (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩ : Sum.inl a ∈ core))
  · exact hxy
  · exact hxy
  · exact hxy

theorem weighted_literal_upper_at_order (hw : ∀ i, 2 ≤ w i)
    (hn : (∑ i, w i) ≤ Fintype.card V) :
    ∃ B : V → V → Prop, Oriented B ∧ WeightedTriangleLiteralSat B w ∧
      (arcs B).card ≤ 2*(∑ i, w i)*Fintype.card V := by
  classical
  let t := Fintype.card V - ∑ i, w i
  have heq : Fintype.card (WeightedPoints w ⊕ Fin t) = Fintype.card V := by
    simp [Fintype.card_sum, WeightedPoints, Fintype.card_sigma, t]
    omega
  obtain ⟨B,hB,hS,hcnt⟩ := weighted_greedy_max_extension
    (weightedInitialCopy w (Fin t)) (weightedInitial_oriented w (Fin t))
    (weighted_initial_no_plus w (Fin t) hw) (by
      rintro (a|a) (b|b) h
      · exact Or.inl (mem_weightedInitialCopy_left w _ a)
      · exact h.elim
      · exact h.elim
      · exact h.elim)
  let e := Fintype.equivOfCardEq heq
  refine ⟨relabel e B,relabel_oriented e hB,weighted_relabel_sat e hS,?_⟩
  rw [relabel_count]
  exact heq ▸ hcnt

/-- Literal two-sided linear bounds for the distinct-size or equal-size
triangle patterns, on every order admitting the starting pattern copy. -/
theorem weighted_linear_literal (hw : ∀ i, 2 ≤ w i)
    (hn : (∑ i, w i) ≤ Fintype.card V)
    (shape : Function.Injective w ∨ ∃ s, ∀ i, w i = s) :
    (∃ B : V → V → Prop, Oriented B ∧ WeightedTriangleLiteralSat B w ∧
      (arcs B).card ≤ 2*(∑ i, w i)*Fintype.card V) ∧
    ∀ B : V → V → Prop, Oriented B → WeightedTriangleLiteralSat B w →
      Fintype.card V ≤ 2*(arcs B).card+1 := by
  refine ⟨weighted_literal_upper_at_order hw hn, fun B hB hs => ?_⟩
  rcases shape with h | ⟨s, h⟩
  · exact weighted_distinct_literal_linear_lower hB hw h hs
  · exact weighted_equal_literal_linear_lower hB hw h hs

end OrientedBlowup


