module

public import problems.oriented_double_weight_saturation.lean.literal
public import problems.oriented_double_weight_saturation.lean.parent_card
public import problems.oriented_weighted_triangle_saturation.lean.weighted_high_witness

/-! Saturated hosts from prime parents with common doubled cards. -/

@[expose] public section

/-! A prime parent with every card doubling the distinguished type supplies
a literal saturated host, of the predicted exact finite cost. -/
namespace OrientedBlowup

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

-- `DoubledCard` is imported from ParentCard.
def doubledCoreArc (R : J → J → Prop) (u : ℕ) (x y : J × Fin u) : Prop := R x.1 y.1

abbrev DoubledHost (R : J → J → Prop) (u : ℕ) (X : Type*) :=
  padArc (doubledCoreArc R u) X

variable {R : J → J → Prop} {Q : I → I → Prop} {h : I} {u : ℕ}
variable {X : Type*} [DecidableEq X]

omit [Fintype J] in
private theorem doubled_in_core (hQ : Complete Q) (hq : 2 ≤ Fintype.card I) (hu : 0 < u)
    (C : WeightedCopy (DoubledHost R u X) Q (oneDoubleWeight h u))
    {z : (J × Fin u) ⊕ X} (hz : z ∈ C.carrier) :
    ∃ p : J × Fin u, z = Sum.inl p := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,hi⟩ := C.mem_carrier.mp hz
  obtain ⟨j,hji⟩ := exists_ne i
  have hc : 0 < (C.part j).card := by rw [C.size,oneDoubleWeight]; split <;> omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hc
  have adj : Adj (DoubledHost R u X) z y := by
    rcases hQ i j hji.symm with e|e
    · exact Or.inl ((C.cross _ _ hji.symm _ hi _ hy).mpr e)
    · exact Or.inr ((C.cross _ _ hji _ hy _ hi).mpr e)
  cases z with
  | inl z => exact ⟨z,rfl⟩
  | inr z => cases y <;> simp [Adj,padArc] at adj

omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq X] in
private theorem doubled_part_unique (hR : Oriented R) (hQ : Complete Q)
    (C : WeightedCopy (DoubledHost R u X) Q (oneDoubleWeight h u))
    {j : J} {p q : Fin u} {a b : I}
    (hp : Sum.inl (j,p) ∈ C.part a) (hq : Sum.inl (j,q) ∈ C.part b) : a = b := by
  by_contra hn
  have hn' : a ≠ b := hn
  rcases hQ a b hn with e|e
  · exact hR.1 j ((C.cross _ _ hn _ hp _ hq).mpr e)
  · exact hR.1 j ((C.cross _ _ hn'.symm _ hq _ hp).mpr e)

/-- An all-block copy would exhibit a proper nonsingleton module of its prime parent. -/
theorem doubled_copy_misses_block (hR : Oriented R) (hp : IsPrime R) (hQ : Complete Q)
    (hq : 2 ≤ Fintype.card I) (hu : 0 < u) (hsize : Fintype.card J = Fintype.card I+2)
    (C : WeightedCopy (DoubledHost R u X) Q (oneDoubleWeight h u)) :
    ∃ j : J, ∀ p : Fin u, (Sum.inl (j,p) : (J × Fin u) ⊕ X) ∉ C.carrier := by
  classical
  by_contra neg
  push Not at neg
  let pts (j : J) : Fin u := Classical.choose (neg j)
  have hpts (j : J) : Sum.inl (j,pts j) ∈ C.carrier := Classical.choose_spec (neg j)
  let f (j : J) : I := Classical.choose (C.mem_carrier.mp (hpts j))
  have hf (j : J) : Sum.inl (j,pts j) ∈ C.part (f j) :=
    Classical.choose_spec (C.mem_carrier.mp (hpts j))
  have surj : Function.Surjective f := by
    intro a
    have hc : 0 < (C.part a).card := by rw [C.size,oneDoubleWeight]; split <;> omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hc
    obtain ⟨⟨j,p⟩,rfl⟩ := doubled_in_core hQ hq hu C (C.part_subset a hz)
    exact ⟨j,doubled_part_unique hR hQ C (hf j) hz⟩
  have notinj : ¬ Function.Injective f := by
    intro hi
    have := Fintype.card_le_of_injective f hi
    omega
  unfold Function.Injective at notinj
  push Not at notinj
  obtain ⟨a,b,he,hab⟩ := notinj
  let M := {j : J | f j = f a}
  have hm : IsModule R M := by
    intro k hk x hx y hy
    change f k ≠ f a at hk
    change f x = f a at hx
    change f y = f a at hy
    have Hx := C.cross _ _ (show f k ≠ f x from hx ▸ hk) _ (hf k) _ (hf x)
    have Hy := C.cross _ _ (show f k ≠ f y from hy ▸ hk) _ (hf k) _ (hf y)
    change R k x ↔ Q (f k) (f x) at Hx
    change R k y ↔ Q (f k) (f y) at Hy
    rw [hx] at Hx
    rw [hy] at Hy
    exact Hx.trans Hy.symm
  rcases hp M hm with hh | hh
  · exact hab (hh (show a ∈ M from rfl) (show b ∈ M from he.symm))
  · let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨c,hc⟩ := exists_ne (f a)
    obtain ⟨j,rfl⟩ := surj c
    exact hc (show j ∈ M by rw [hh]; exact Set.mem_univ _)

/-- The capacity of the remaining blocks equals the size of the pattern. -/
theorem doubled_copy_uses_all_other_blocks (hR : Oriented R) (hp : IsPrime R)
    (hQ : Complete Q) (hq : 2 ≤ Fintype.card I) (hu : 0 < u)
    (hsize : Fintype.card J = Fintype.card I+2)
    (C : WeightedCopy (DoubledHost R u X) Q (oneDoubleWeight h u)) :
    ∃ j : J, ∀ (i : J) (p : Fin u),
      (Sum.inl (i,p) : (J × Fin u) ⊕ X) ∈ C.carrier ↔ i ≠ j := by
  classical
  obtain ⟨j,hj⟩ := doubled_copy_misses_block hR hp hQ hq hu hsize C
  let F : Finset ((J × Fin u) ⊕ X) :=
    (((Finset.univ : Finset J).erase j) ×ˢ (Finset.univ : Finset (Fin u))).map
      ⟨Sum.inl,Sum.inl_injective⟩
  have mem (i : J) (p : Fin u) :
      (Sum.inl (i,p) : (J × Fin u) ⊕ X) ∈ F ↔ i ≠ j := by
    constructor
    · intro h
      obtain ⟨x,hx,hx'⟩ := Finset.mem_map.mp h
      have ex : x = (i,p) := Sum.inl.inj hx'
      simpa [ex] using (Finset.mem_product.mp hx).1
    · intro h
      exact Finset.mem_map.mpr ⟨(i,p),Finset.mem_product.mpr ⟨by simp [h],Finset.mem_univ _⟩,rfl⟩
  have sub : C.carrier ⊆ F := by
    intro z hz
    obtain ⟨⟨i,p⟩,rfl⟩ := doubled_in_core hQ hq hu C hz
    exact (mem i p).mpr (fun e => hj p (e ▸ hz))
  have cF : F.card = (Fintype.card I+1)*u := by
    simp [F,Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ j),hsize]
  have eq : C.carrier = F := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [cF,C.carrier_size,oneDoubleWeight_sum]
  exact ⟨j,fun i p => by rw [eq]; exact mem i p⟩

theorem doubled_host_free (hR : Oriented R) (hp : IsPrime R)
    (hQ : Complete Q) (hq : 2 ≤ Fintype.card I) (hu : 0 < u)
    (hsize : Fintype.card J = Fintype.card I+2) :
    ¬ GeneralWeightedPlusCopy (DoubledHost R u X) Q (oneDoubleWeight h u) := by
  rintro ⟨C,x,y,hxy,hx,hy⟩
  obtain ⟨j,hj⟩ := doubled_copy_uses_all_other_blocks hR hp hQ hq hu hsize C
  rcases x with a | a <;> rcases y with b | b
  · have ha : a.1 = j := by by_contra hn; exact hx ((hj a.1 a.2).mpr hn)
    have hb : b.1 = j := by by_contra hn; exact hy ((hj b.1 b.2).mpr hn)
    change R a.1 b.1 at hxy
    rw [ha,hb] at hxy
    exact hR.1 _ hxy
  · exact hxy
  · exact hxy
  · exact hxy

end OrientedBlowup

namespace OrientedBlowup

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {R : J → J → Prop} {Q : I → I → Prop} {h : I} {u : ℕ}

private def cardSlotPlace (X : Type*) (v : J) :
    ({z : J // z ≠ v} × Fin u) ↪ ((J × Fin u) ⊕ X) :=
  ⟨fun p => Sum.inl (p.1.val,p.2), by
    intro x y e
    change (Sum.inl (x.1.val,x.2) : (J × Fin u) ⊕ X) = Sum.inl (y.1.val,y.2) at e
    have H := Sum.inl.inj e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst H)) (congrArg (fun z : J × Fin u => z.2) H)⟩

private def doubledCardPart (X : Type*) (v : J) (f : {z : J // z ≠ v} → I) (i : I) :
    Finset ((J × Fin u) ⊕ X) :=
  (((Finset.univ : Finset {z : J // z ≠ v}).filter (fun z => f z = i)) ×ˢ
    (Finset.univ : Finset (Fin u))).map (cardSlotPlace X v)

omit [Fintype I] in
private theorem mem_doubledCardPart (X : Type*) (v : J) (f : {z : J // z ≠ v} → I)
    (i : I) {a : (J × Fin u) ⊕ X} :
    a ∈ doubledCardPart X v f i ↔
      ∃ (z : {z : J // z ≠ v}) (p : Fin u), f z = i ∧ a = Sum.inl (z.val,p) := by
  constructor
  · intro hm
    obtain ⟨⟨z,p⟩,hp,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨z,p,(Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2,rfl⟩
  · rintro ⟨z,p,hz,rfl⟩
    exact Finset.mem_map.mpr ⟨(z,p),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,Finset.mem_univ _⟩,rfl⟩

theorem doubled_card_copy_avoids (X : Type*) [DecidableEq X] (cards : DoubledCard R Q h) (v : J) :
    ∃ C : WeightedCopy (DoubledHost R u X) Q (oneDoubleWeight h u),
      (∀ a : X, Sum.inr a ∉ C.carrier) ∧
      (∀ p : Fin u, Sum.inl (v,p) ∉ C.carrier) := by
  obtain ⟨f,sz,arc⟩ := cards v
  let C : WeightedCopy (DoubledHost R u X) Q (oneDoubleWeight h u) :=
    { part := doubledCardPart X v f
      size := fun i => by
        unfold doubledCardPart
        rw [Finset.card_map,Finset.card_product,sz,Finset.card_univ,Fintype.card_fin]
        unfold oneDoubleWeight
        split <;> simp
      disjoint := fun i j ne => by
        rw [Finset.disjoint_left]
        intro x hx hy
        obtain ⟨a,p,ha,rfl⟩ := (mem_doubledCardPart X v f i).mp hx
        obtain ⟨b,q,hb,e⟩ := (mem_doubledCardPart X v f j).mp hy
        have ab : a = b := Subtype.ext (congrArg Prod.fst (Sum.inl.inj e))
        exact ne (ha.symm.trans ((congrArg f ab).trans hb))
      cross := fun i j ne x hx y hy => by
        obtain ⟨a,p,ha,rfl⟩ := (mem_doubledCardPart X v f i).mp hx
        obtain ⟨b,q,hb,rfl⟩ := (mem_doubledCardPart X v f j).mp hy
        have hh := arc a b (by simpa only [ha,hb] using ne)
        change R a.val b.val ↔ Q i j
        simpa only [ha,hb] using hh }
  refine ⟨C,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := C.mem_carrier.mp ha
    obtain ⟨z,p,_,e⟩ := (mem_doubledCardPart X v f i).mp hi
    cases e
  · intro p hp
    obtain ⟨i,hi⟩ := C.mem_carrier.mp hp
    obtain ⟨z,q,_,e⟩ := (mem_doubledCardPart X v f i).mp hi
    exact z.property ((congrArg Prod.fst (Sum.inl.inj e)).symm)

variable {X : Type*} [DecidableEq X]

omit [Fintype J] in
private theorem doubled_add_from_avoid
    (C : WeightedCopy (DoubledHost R u X) Q (oneDoubleWeight h u))
    {a b : (J × Fin u) ⊕ X} (ha : a ∉ C.carrier) (hb : b ∉ C.carrier) :
    GeneralWeightedPlusCopy (Insert (DoubledHost R u X) a b) Q (oneDoubleWeight h u) := by
  let D : WeightedCopy (Insert (DoubledHost R u X) a b) Q (oneDoubleWeight h u) :=
    ⟨C.part,C.size,C.disjoint,fun i j ne x hx y hy =>
      ⟨fun e => e.elim (fun e => (C.cross i j ne x hx y hy).mp e)
        (fun e => (ha (e.1 ▸ C.part_subset i hx)).elim),
       fun e => Or.inl ((C.cross i j ne x hx y hy).mpr e)⟩⟩
  exact ⟨D,a,b,Or.inr ⟨rfl,rfl⟩,ha,hb⟩

theorem doubled_host_sat (hR : Tournament R) (hp : IsPrime R) (hQ : Complete Q)
    (hq : 2 ≤ Fintype.card I) (hu : 0 < u) (hsize : Fintype.card J = Fintype.card I+2)
    (cards : DoubledCard R Q h) :
    Oriented (DoubledHost R u X) ∧
      GeneralWeightedLiteralSat (DoubledHost R u X) Q (oneDoubleWeight h u) := by
  refine ⟨padArc_oriented X ⟨fun a => hR.1.1 a.1,fun a b => hR.1.2 a.1 b.1⟩,
    doubled_host_free hR.1 hp hQ hq hu hsize,?_⟩
  intro a b _ nonadj
  rcases a with a|a <;> rcases b with b|b
  · have eq : a.1 = b.1 := by
      by_contra hn
      exact nonadj (hR.2 _ _ hn)
    obtain ⟨C,_,hb⟩ := doubled_card_copy_avoids (u := u) X cards a.1
    exact doubled_add_from_avoid C (hb a.2) (by simpa only [eq] using hb b.2)
  · obtain ⟨C,ha,hb⟩ := doubled_card_copy_avoids (u := u) X cards a.1
    exact doubled_add_from_avoid C (hb a.2) (ha b)
  · obtain ⟨C,ha,hb⟩ := doubled_card_copy_avoids (u := u) X cards b.1
    exact doubled_add_from_avoid C (ha a) (hb b.2)
  · obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card J)
    obtain ⟨C,ha,_⟩ := doubled_card_copy_avoids (u := u) X cards j
    exact doubled_add_from_avoid C (ha a) (ha b)

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq X] in
theorem doubled_host_arcs [Fintype X] (hR : Tournament R) :
    (arcs (DoubledHost R u X)).card = (Fintype.card J).choose 2 * u^2 := by
  classical
  rw [padArc_count]
  have fibres (i : J) :
      ((Finset.univ : Finset (J × Fin u)).filter (fun x => x.1 = i)).card = u := by
    have e : (Finset.univ : Finset (J × Fin u)).filter (fun x => x.1 = i) =
        ({i} : Finset J) ×ˢ (Finset.univ : Finset (Fin u)) := by
      ext z
      rcases z with ⟨a,b⟩
      simp [eq_comm]
    rw [e,Finset.card_product,Finset.card_singleton,Finset.card_univ,Fintype.card_fin,one_mul]
  have eq := quotient_count (A := doubledCoreArc R u) (R := R)
    Prod.fst (by intro x y; rfl) fibres
  rw [eq,tournament_arcs hR,pow_two]

end OrientedBlowup

namespace OrientedBlowup

variable {V W I : Type*} [DecidableEq V] [DecidableEq W] [Fintype I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

private theorem general_weighted_plus_relabel (e : V ≃ W) :
    GeneralWeightedPlusCopy (relabel e A) Q w ↔ GeneralWeightedPlusCopy A Q w := by
  constructor
  · rintro ⟨C,x,y,hxy,hx,hy⟩
    have hh : ∀ a b, relabel e A a b ↔ A (e.symm a) (e.symm b) := fun _ _ => Iff.rfl
    exact ⟨C.generalMapWeighted e.symm.toEmbedding hh,e.symm x,e.symm y,hxy,
      fun h => hx ((C.mem_generalMapWeighted_carrier e.symm.toEmbedding hh).mp h),
      fun h => hy ((C.mem_generalMapWeighted_carrier e.symm.toEmbedding hh).mp h)⟩
  · rintro ⟨C,x,y,hxy,hx,hy⟩
    have hh : ∀ a b, A a b ↔ relabel e A (e a) (e b) := by
      intro a b
      simp [relabel]
    exact ⟨C.generalMapWeighted e.toEmbedding hh,e x,e y,(hh x y).mp hxy,
      fun h => hx ((C.mem_generalMapWeighted_carrier e.toEmbedding hh).mp h),
      fun h => hy ((C.mem_generalMapWeighted_carrier e.toEmbedding hh).mp h)⟩

theorem general_weighted_relabel_sat (e : V ≃ W) (h : GeneralWeightedLiteralSat A Q w) :
    GeneralWeightedLiteralSat (relabel e A) Q w := by
  refine ⟨fun h' => h.1 ((general_weighted_plus_relabel e).mp h'),?_⟩
  intro x y he hn
  have inserted : Insert (relabel e A) x y =
      relabel e (Insert A (e.symm x) (e.symm y)) := by
    funext a b
    exact propext (by simp [Insert,relabel])
  rw [inserted,general_weighted_plus_relabel]
  exact h.2 _ _ (fun h => he (e.symm.injective h)) hn

end OrientedBlowup

namespace OrientedBlowup

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {R : J → J → Prop} {Q : I → I → Prop} {h : I} {u n : ℕ}

omit [DecidableEq J] [Fintype I] [DecidableEq I] in
private noncomputable def doubled_order_equiv (hn : Fintype.card J*u ≤ n) :
    ((J × Fin u) ⊕ Fin (n-Fintype.card J*u)) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod]; omega)

/-- Literal saturation and the exact arc count at every sufficiently large
order, given a prime parent with all prescribed deletion cards. -/
theorem oneDouble_prime_parent_witness (hR : Tournament R) (hp : IsPrime R)
    (hQ : Complete Q) (hq : 2 ≤ Fintype.card I) (hu : 0 < u)
    (hsize : Fintype.card J = Fintype.card I+2) (cards : DoubledCard R Q h)
    (hn : (Fintype.card I+2)*u ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧
      GeneralWeightedLiteralSat B Q (oneDoubleWeight h u) ∧
      (arcs B).card = (Fintype.card I+2).choose 2 * u^2 := by
  classical
  have hN : Fintype.card J*u ≤ n := by rwa [hsize]
  let X := Fin (n-Fintype.card J*u)
  let e := doubled_order_equiv hN
  obtain ⟨hO,hS⟩ := doubled_host_sat (X := X) hR hp hQ hq hu hsize cards
  refine ⟨relabel e _,relabel_oriented e hO,general_weighted_relabel_sat e hS,?_⟩
  rw [relabel_count, doubled_host_arcs hR,hsize]

end OrientedBlowup
