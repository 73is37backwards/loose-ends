module

public import problems.oriented_transitive_weight_saturation.lean.weighted_component_bridge

public import problems.oriented_transitive_weight_saturation.lean.dominant_ranking_base
public import problems.oriented_transitive_weight_saturation.lean.literal_avoidance
public import problems.oriented_double_weight_saturation.lean.parent_sufficiency

/-! Exact eventual oriented saturation for arbitrary positive transitive
blow-up weights with a disjoint directed arc. -/


@[expose] public section

namespace OrientedBlowup

variable {q : ℕ} {w : Fin q → ℕ}

private theorem weightedPrefixMono (w : Fin q → ℕ) {a b : ℕ} (le : a ≤ b) :
    orderedPrefixMass w a ≤ orderedPrefixMass w b := by
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  omega

private theorem weightedPrefixFull (w : Fin q → ℕ) :
    orderedPrefixMass w q = ∑ i,w i := by
  simp [orderedPrefixMass, Fin.is_lt]

private def weightedRank (w : Fin q → ℕ) (i : Fin q) : Fin (w i) ↪ Fin (∑ i,w i) where
  toFun j := ⟨orderedPrefixMass w i.val + j.val,by
    have le := weightedPrefixMono w (Nat.succ_le_of_lt i.isLt)
    rw [orderedPrefixMass_succ w i,weightedPrefixFull] at le
    have hj := j.isLt
    omega⟩
  inj' a b eq := Fin.ext (by
    have h := congrArg Fin.val eq
    change orderedPrefixMass w i.val + a.val = orderedPrefixMass w i.val + b.val at h
    omega)

private theorem weightedRank_lt {i j : Fin q} (h : i < j) (a : Fin (w i)) (b : Fin (w j)) :
    weightedRank w i a < weightedRank w j b := by
  have le := weightedPrefixMono w (by exact Nat.succ_le_of_lt h)
  rw [orderedPrefixMass_succ w i] at le
  have ha := a.isLt
  change orderedPrefixMass w i.val + a.val < orderedPrefixMass w j.val + b.val
  omega

private def weightedTransitiveBaseCopy (w : Fin q → ℕ) :
    WeightedCopy (TransArc (∑ i,w i)) (TransArc q) w where
  part i := Finset.univ.map (weightedRank w i)
  size i := by simp
  disjoint i j ne := by
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hxi
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hxj
    rcases lt_or_gt_of_ne ne with h|h
    · exact (ne_of_lt (weightedRank_lt h a b)) (ha.trans hb.symm)
    · exact (ne_of_gt (weightedRank_lt h b a)) (ha.trans hb.symm)
  cross i j ne x hx y hy := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨fun _ => h,fun _ => weightedRank_lt h a b⟩
    · exact ⟨fun hh => (not_lt_of_gt (weightedRank_lt h b a) hh).elim,
        fun hh => (not_lt_of_gt h hh).elim⟩

private noncomputable def weightedCardAvoidEmb (X : Type*) (d : Fin ((∑ i, w i)+1)) :
    Fin ((∑ i, w i)) ↪ (Fin ((∑ i, w i)+1) ⊕ X) :=
  ⟨fun j => Sum.inl ((Finset.univ.erase d).orderEmbOfFin
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; omega) j),
   fun a b h => (Finset.orderEmbOfFin _ _).injective (Sum.inl.inj h)⟩

private theorem weightedCardAvoidEmb_avoids (X : Type*) (d : Fin ((∑ i, w i)+1)) (j : Fin ((∑ i, w i))) :
    weightedCardAvoidEmb X d j ≠ Sum.inl d := by
  intro h
  have hs := (Finset.univ.erase d).orderEmbOfFin_mem
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; omega) j
  exact Finset.notMem_erase d _ (Sum.inl.inj h ▸ hs)

private theorem weightedCardAvoidEmb_arc (X : Type*) (d : Fin ((∑ i, w i)+1)) (i j : Fin ((∑ i, w i))) :
    TransArc ((∑ i, w i)) i j ↔ TransitiveHost ((∑ i, w i)) X (weightedCardAvoidEmb X d i) (weightedCardAvoidEmb X d j) :=
  ((Finset.orderEmbOfFin _ _).lt_iff_lt).symm

private theorem weightedHostCardCopy {X : Type*} [DecidableEq X] (d : Fin ((∑ i, w i)+1)) :
    ∃ C : WeightedCopy (TransitiveHost ((∑ i, w i)) X) (TransArc q) w,
      (∀ i : X, Sum.inr i ∉ C.carrier) ∧ Sum.inl d ∉ C.carrier := by
  let C := (weightedTransitiveBaseCopy w).generalMapWeighted (weightedCardAvoidEmb X d) (weightedCardAvoidEmb_arc X d)
  have old {z : Fin ((∑ i, w i)+1) ⊕ X} (hz : z ∈ C.carrier) :
      ∃ j : Fin ((∑ i, w i)), weightedCardAvoidEmb X d j = z := by
    obtain ⟨i,hi⟩ := C.mem_carrier.mp hz
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
    exact ⟨j,hj⟩
  refine ⟨C,?_ ,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := old hi
    cases hj
  · intro h
    obtain ⟨j,hj⟩ := old h
    exact weightedCardAvoidEmb_avoids X d j hj

/-- A transitive tournament of order r+1, plus isolates, is a literal
    saturation witness for the independent blow-up of the transitive base. -/
theorem weighted_transitive_host_sat {X : Type*} [DecidableEq X]
    (hq : 2 ≤ q) (hw : ∀ i, 0 < w i) :
    GeneralWeightedLiteralSat (TransitiveHost ((∑ i, w i)) X) (TransArc q) w := by
  classical
  let A := TransitiveHost ((∑ i, w i)) X
  have hA := transitiveHost_oriented ((∑ i, w i)) X
  have hQ := (transArc_tournament q).2
  constructor
  · intro h
    obtain ⟨C,u,v,huv,hu,hv⟩ := h
    let B : Finset (Fin ((∑ i, w i)+1) ⊕ X) :=
      (Finset.univ : Finset (Fin ((∑ i, w i)+1))).map ⟨Sum.inl,Sum.inl_injective⟩
    have memLeft (x : Fin ((∑ i, w i)+1)) : Sum.inl x ∈ B := Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩
    have neither {x y : Fin ((∑ i, w i)+1) ⊕ X} (hxy : A x y) : x ∈ B ∧ y ∈ B := by
      cases x <;> cases y
      · exact ⟨memLeft _,memLeft _⟩
      · exact False.elim hxy
      · exact False.elim hxy
      · exact False.elim hxy
    have sub : C.carrier ⊆ B := by
      intro x hx
      obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
      have misc : ∀ i : Fin q, ∃ j : Fin q, j ≠ i := by
        intro i
        by_cases z : i.val = 0
        · exact ⟨⟨1,by omega⟩,fun e => by have h := congrArg Fin.val e; simp at h; omega⟩
        · exact ⟨⟨0,by omega⟩,fun e => z (by simpa using (congrArg Fin.val e).symm)⟩
      obtain ⟨j,hj⟩ := misc i
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j : 0 < (C.part j).card)
      have hy := C.general_adj_of_classes hQ hj.symm hi hy
      exact hy.elim (fun h => (neither h).1) (fun h => (neither h).2)
    have ne : u ≠ v := fun eq => hA.1 u (eq.symm ▸ huv)
    have ub : insert u (insert v C.carrier) ⊆ B := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (neither huv).1
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (neither huv).2
      · exact sub hx
    have cnt := Finset.card_le_card ub
    rw [Finset.card_insert_of_notMem (by simp [ne,hu]),
        Finset.card_insert_of_notMem hv,C.carrier_size] at cnt
    have bsize : B.card = (∑ i, w i)+1 := by simp [B]
    omega
  · intro a b hab hn
    have d : ∃ d : Fin ((∑ i, w i)+1), (∀ i, a = Sum.inl i → i = d) ∧
        (∀ i, b = Sum.inl i → i = d) := by
      rcases a with x|x <;> rcases b with y|y
      · have xy : x ≠ y := fun h => hab (congrArg _ h)
        have hxy : Adj A (Sum.inl x) (Sum.inl y) := (transArc_tournament _).2 x y xy
        exact (hn hxy).elim
      · refine ⟨x, ?_, ?_⟩
        · intro i eq
          exact (Sum.inl.inj eq).symm
        · intro i eq
          cases eq
      · refine ⟨y, ?_, ?_⟩
        · intro i eq
          cases eq
        · intro i eq
          exact (Sum.inl.inj eq).symm
      · have pos : 0 < (∑ i, w i)+1 := by omega
        refine ⟨⟨0,pos⟩, ?_, ?_⟩
        · intro i eq
          cases eq
        · intro i eq
          cases eq
    obtain ⟨d,hdA,hdB⟩ := d
    obtain ⟨C,hi,hC⟩ := weightedHostCardCopy (w := w) (X := X) d
    have ha : a ∉ C.carrier := by
      rcases a with x|x
      · simpa [hdA x rfl] using hC
      · exact hi x
    have hb : b ∉ C.carrier := by
      rcases b with x|x
      · simpa [hdB x rfl] using hC
      · exact hi x
    let D : WeightedCopy (Insert A a b) (TransArc q) w :=
      ⟨C.part,C.size,C.disjoint,fun i j ne x hx y hy =>
        ⟨fun HH => HH.elim (fun h => (C.cross i j ne x hx y hy).mp h)
          (fun h => (ha (h.1 ▸ C.part_subset i hx)).elim),
         fun HH => Or.inl ((C.cross i j ne x hx y hy).mpr HH)⟩⟩
    exact ⟨D,a,b,Or.inr ⟨rfl,rfl⟩,ha,hb⟩


theorem transitive_weighted_upper_order (hq : 2 ≤ q) (hw : ∀ i, 0 < w i)
    (n : ℕ) (hn : (∑ i,w i)+1 ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ GeneralWeightedLiteralSat B (TransArc q) w ∧
      (arcs B).card = ((∑ i,w i)+1).choose 2 := by
  classical
  let r := ∑ i,w i
  let X := Fin (n-(r+1))
  let A := TransitiveHost r X
  have hCard : Fintype.card (Fin (r+1) ⊕ X) = n := by simp [X]; dsimp [r] at hn ⊢; omega
  let e : (Fin (r+1) ⊕ X) ≃ Fin n := Fintype.equivFinOfCardEq hCard
  exact ⟨relabel e A,relabel_oriented e (transitiveHost_oriented _ _),
    general_weighted_relabel_sat e (weighted_transitive_host_sat hq hw),
    (relabel_count e).trans (transitive_host_arcs _ _)⟩

theorem transitive_weighted_exact_at_order_of_lower (hq : 2 ≤ q) (hw : ∀ i, 0 < w i)
    (n : ℕ) (hn : (∑ i,w i)+1 ≤ n) (large : 2*((∑ i,w i)+1).choose 2 ≤ n)
    (lower : ∀ B : Fin n → Fin n → Prop, Oriented B → GeneralWeightedLiteralSat B (TransArc q) w →
      ∀ a b, a ≠ b → Isolated B a → Isolated B b →
      ((∑ i,w i)+1).choose 2 ≤ (arcs B).card) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ GeneralWeightedLiteralSat B (TransArc q) w ∧
      (arcs B).card = ((∑ i,w i)+1).choose 2 ∧
      ∀ D : Fin n → Fin n → Prop, Oriented D → GeneralWeightedLiteralSat D (TransArc q) w →
        ((∑ i,w i)+1).choose 2 ≤ (arcs D).card := by
  obtain ⟨B,hB,hSat,hcount⟩ := transitive_weighted_upper_order hq hw n hn
  refine ⟨B,hB,hSat,hcount,?_⟩
  intro D hD hDS
  by_contra bad
  have sz : 2*(arcs D).card+2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := D) sz
  exact bad (lower D hD hDS a b hab ha hb)

section Small

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop}

private def WeightedTwoDisjoint (A : V → V → Prop) : Prop :=
  ∃ x y u v, A x y ∧ A u v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y

omit [Fintype V] in
private theorem weighted_two_disjoint_iff {w : Fin 2 → ℕ} (h : ∀ i, w i = 1) (ho : Oriented A) :
    GeneralWeightedPlusCopy A (TransArc 2) w ↔ WeightedTwoDisjoint A := by
  constructor
  · rintro ⟨C,u,v,huv,hu,hv⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size,h]; decide : 0 < (C.part 0).card)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [C.size,h]; decide : 0 < (C.part 1).card)
    exact ⟨x,y,u,v,(C.cross 0 1 (by decide) x hx y hy).mpr (by change (0 : Fin 2) < 1; decide),huv,
      fun e => hu (e.symm ▸ C.part_subset 0 hx),fun e => hu (e.symm ▸ C.part_subset 1 hy),
      fun e => hv (e.symm ▸ C.part_subset 0 hx),fun e => hv (e.symm ▸ C.part_subset 1 hy)⟩
  · rintro ⟨x,y,u,v,hxy,huv,ux,uy,vx,vy⟩
    have ne : x ≠ y := fun e => ho.1 x (e.symm ▸ hxy)
    let C : WeightedCopy A (TransArc 2) w :=
      { part := fun i => if i = 0 then {x} else {y}
        size := by intro i; rw [h]; split <;> simp
        disjoint := by intro i j ij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ne]
        cross := by
          intro i j ij a ha b hb
          fin_cases i <;> fin_cases j <;> simp_all [TransArc, ho.2 x y hxy] }
    refine ⟨C,u,v,huv,?_,?_⟩
    · intro hu
      obtain ⟨i,hi⟩ := C.mem_carrier.mp hu
      fin_cases i <;> simp_all [C]
    · intro hv
      obtain ⟨i,hi⟩ := C.mem_carrier.mp hv
      fin_cases i <;> simp_all [C]

omit [Fintype V] in
private theorem weighted_two_exists_avoiding {w : Fin 2 → ℕ} (h : ∀ i, w i = 1)
    (ho : Oriented A) (sat : GeneralWeightedLiteralSat A (TransArc 2) w)
    {a b : V} (ne : a ≠ b) (ha : Isolated A a) :
    ∃ x y, A x y ∧ x ≠ b ∧ y ≠ b := by
  have hn := ha b
  obtain ⟨x,y,u,v,hxy,huv,ux,uy,vx,vy⟩ :=
    (weighted_two_disjoint_iff h (insert_oriented ho ne hn)).mp (sat.2 a b ne hn)
  rcases hxy with oldxy | ⟨rfl,rfl⟩
  · rcases huv with olduv | ⟨rfl,rfl⟩
    · exact (sat.1 ((weighted_two_disjoint_iff h ho).mpr ⟨x,y,u,v,oldxy,olduv,ux,uy,vx,vy⟩)).elim
    · exact ⟨x,y,oldxy,vx.symm,vy.symm⟩
  · rcases huv with olduv | ⟨rfl,rfl⟩
    · exact ⟨u,v,olduv,uy,vy⟩
    · exact (ux rfl).elim

omit [Fintype V] in
omit [DecidableEq V] in
private theorem isolated_ne_left (ha : Isolated A a) (hxy : A x y) : a ≠ x :=
  fun eq => ha y (Or.inl (eq.symm ▸ hxy))

omit [Fintype V] in
omit [DecidableEq V] in
private theorem isolated_ne_right (ha : Isolated A a) (hxy : A x y) : a ≠ y :=
  fun eq => ha x (Or.inr (eq.symm ▸ hxy))

theorem transitive_weighted_two_lower {w : Fin 2 → ℕ} (h : ∀ i, w i = 1)
    (ho : Oriented A) (sat : GeneralWeightedLiteralSat A (TransArc 2) w)
    {a b : V} (ab : a ≠ b) (ha : Isolated A a) : 3 ≤ (arcs A).card := by
  classical
  obtain ⟨x,y,hxy,_,_⟩ := weighted_two_exists_avoiding h ho sat ab ha
  obtain ⟨u,v,huv,ux,vx⟩ := weighted_two_exists_avoiding h ho sat (isolated_ne_left ha hxy) ha
  obtain ⟨s,t,hst,sy,ty⟩ := weighted_two_exists_avoiding h ho sat (isolated_ne_right ha hxy) ha
  have h1 : (x,y) ≠ (u,v) := fun e => ux (Prod.mk.inj e).1.symm
  have h2 : (x,y) ≠ (s,t) := fun e => ty (Prod.mk.inj e).2.symm
  have h3 : (u,v) ≠ (s,t) := by
    intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact sat.1 ((weighted_two_disjoint_iff h ho).mpr ⟨x,y,u,v,hxy,huv,ux,sy,vx,ty⟩)
  have sub : ({(x,y),(u,v),(s,t)} : Finset (V × V)) ⊆ arcs A := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact mem_arcs.mpr hxy
    · exact mem_arcs.mpr huv
    · exact mem_arcs.mpr hst
  have cnt := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [h1,h2]),Finset.card_insert_of_notMem (by simp [h3]),Finset.card_singleton] at cnt
  exact cnt

end Small

theorem transitive_weighted_exact_at_order (hq : 2 ≤ q) (hw : ∀ i, 0 < w i)
    (n : ℕ) (large : 2*((∑ i,w i)+1).choose 2 ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ GeneralWeightedLiteralSat B (TransArc q) w ∧
      (arcs B).card = ((∑ i,w i)+1).choose 2 ∧
      ∀ D : Fin n → Fin n → Prop, Oriented D → GeneralWeightedLiteralSat D (TransArc q) w →
        ((∑ i,w i)+1).choose 2 ≤ (arcs D).card := by
  have qle : q ≤ ∑ i,w i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin q => 1)
      (g := w) (fun i _ => hw i)
  have hc : (∑ i,w i)+1 ≤ ((∑ i,w i)+1).choose 2 := by
    rw [Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact Nat.mul_le_mul_left _ (by omega)
  apply transitive_weighted_exact_at_order_of_lower hq hw n (by omega) large
  intro B hA hSat a b hab ha hb
  by_cases hh : 3 ≤ ∑ i,w i
  · exact transitive_weighted_lower_of_two_isolates hA hq hw hh hSat hab ha hb
  · have eq : q = 2 := by omega
    subst q
    have r2 : ∑ i,w i = 2 := by omega
    have hw1 (i : Fin 2) : w i = 1 := by
      rw [Fin.sum_univ_two] at r2
      have h0 := hw 0
      have h1 := hw 1
      fin_cases i
      · change w 0 = 1; omega
      · change w 1 = 1; omega
    simpa [r2] using transitive_weighted_two_lower hw1 hA hSat hab ha

end OrientedBlowup

#print axioms OrientedBlowup.transitive_weighted_upper_order
#print axioms OrientedBlowup.transitive_weighted_two_lower
#print axioms OrientedBlowup.transitive_weighted_exact_at_order
