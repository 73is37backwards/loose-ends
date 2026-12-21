module

public import problems.oriented_tournament_blowup_saturation.lean.transitive_component_bridge

@[expose] public section

namespace OrientedBlowup

variable {q s : ℕ}

theorem transArc_tournament (q : ℕ) : Tournament (TransArc q) := by
  refine ⟨⟨fun _ => lt_irrefl _,fun _ _ h => not_lt_of_gt h⟩,?_⟩
  intro i j h
  exact lt_or_gt_of_ne h

def TransitiveHost (r : ℕ) (X : Type*) : (Fin (r+1) ⊕ X) → (Fin (r+1) ⊕ X) → Prop
  | .inl a, .inl b => a < b
  | _, _ => False

theorem transitiveHost_oriented (r : ℕ) (X : Type*) : Oriented (TransitiveHost r X) := by
  constructor
  · intro x
    cases x with
    | inl a => exact lt_irrefl a
    | inr _ => exact id
  · intro x y h
    cases x <;> cases y
    · exact not_lt_of_gt h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h

private def tfRank (i : Fin q) : Fin s ↪ Fin (q*s) :=
  ⟨fun j => finProdFinEquiv (i,j),fun _ _ h =>
    congrArg Prod.snd (finProdFinEquiv.injective h)⟩

private theorem tfRank_lt {i j : Fin q} (h : i < j) (k l : Fin s) :
    tfRank i k < tfRank j l := by
  change k.val+s*i.val < l.val+s*j.val
  have hh : (i.val+1)*s ≤ j.val*s := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,one_mul] at hh
  rw [Nat.mul_comm s i.val,Nat.mul_comm s j.val]
  omega

private def transitiveBaseCopy (q s : ℕ) : Copy (TransArc (q*s)) (TransArc q) s where
  part i := Finset.univ.map (tfRank i)
  size i := by simp
  disjoint i j hne := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,hea⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,heb⟩ := Finset.mem_map.mp hy
    exact hne (congrArg Prod.fst (finProdFinEquiv.injective (hea.trans heb.symm)))
  cross i j hne x hx y hy := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨fun _ => h,fun _ => tfRank_lt h a b⟩
    · exact ⟨fun hh => (not_lt_of_gt (tfRank_lt h b a) hh).elim,
        fun hh => (not_lt_of_gt h hh).elim⟩

private noncomputable def cardAvoidEmb (X : Type*) (d : Fin (q*s+1)) :
    Fin (q*s) ↪ (Fin (q*s+1) ⊕ X) :=
  ⟨fun j => Sum.inl ((Finset.univ.erase d).orderEmbOfFin
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; omega) j),
   fun a b h => (Finset.orderEmbOfFin _ _).injective (Sum.inl.inj h)⟩

private theorem cardAvoidEmb_avoids (X : Type*) (d : Fin (q*s+1)) (j : Fin (q*s)) :
    cardAvoidEmb X d j ≠ Sum.inl d := by
  intro h
  have hs := (Finset.univ.erase d).orderEmbOfFin_mem
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; omega) j
  exact Finset.notMem_erase d _ (Sum.inl.inj h ▸ hs)

private theorem cardAvoidEmb_arc (X : Type*) (d : Fin (q*s+1)) (i j : Fin (q*s)) :
    TransArc (q*s) i j ↔ TransitiveHost (q*s) X (cardAvoidEmb X d i) (cardAvoidEmb X d j) :=
  ((Finset.orderEmbOfFin _ _).lt_iff_lt).symm

private theorem hostCardCopy {X : Type*} [DecidableEq X] (d : Fin (q*s+1)) :
    ∃ C : Copy (TransitiveHost (q*s) X) (TransArc q) s,
      (∀ i : X, Sum.inr i ∉ C.carrier) ∧ Sum.inl d ∉ C.carrier := by
  let C := (transitiveBaseCopy q s).map (cardAvoidEmb X d) (cardAvoidEmb_arc X d)
  have old {z : Fin (q*s+1) ⊕ X} (hz : z ∈ C.carrier) :
      ∃ j : Fin (q*s), cardAvoidEmb X d j = z := by
    obtain ⟨i,hi⟩ := C.mem_carrier.mp hz
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
    exact ⟨j,hj⟩
  refine ⟨C,?_ ,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := old hi
    cases hj
  · intro h
    obtain ⟨j,hj⟩ := old h
    exact cardAvoidEmb_avoids X d j hj

/-- A transitive tournament of order qs+1, plus isolates, is a literal
    saturation witness for the independent blow-up of the transitive base. -/
theorem transitive_host_sat {X : Type*} [DecidableEq X]
    (hq : 2 ≤ q) (hs : 2 ≤ s) :
    LiteralSat (TransitiveHost (q*s) X) (TransArc q) s := by
  classical
  let A := TransitiveHost (q*s) X
  have hA := transitiveHost_oriented (q*s) X
  have hQ := (transArc_tournament q).2
  have hq' : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  constructor
  · intro h
    obtain ⟨C,u,v,huv,hu,hv⟩ := h
    let B : Finset (Fin (q*s+1) ⊕ X) :=
      (Finset.univ : Finset (Fin (q*s+1))).map ⟨Sum.inl,Sum.inl_injective⟩
    have memLeft (x : Fin (q*s+1)) : Sum.inl x ∈ B := Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩
    have neither {x y : Fin (q*s+1) ⊕ X} (hxy : A x y) : x ∈ B ∧ y ∈ B := by
      cases x <;> cases y
      · exact ⟨memLeft _,memLeft _⟩
      · exact False.elim hxy
      · exact False.elim hxy
      · exact False.elim hxy
    have sub : C.carrier ⊆ B := by
      intro x hx
      obtain ⟨y,z,_,hy,_⟩ := C.two_neighbors hQ hs hq' hx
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
        Finset.card_insert_of_notMem hv,C.carrier_size,Fintype.card_fin] at cnt
    have bsize : B.card = q*s+1 := by simp [B]
    omega
  · intro a b hab hn
    have d : ∃ d : Fin (q*s+1), (∀ i, a = Sum.inl i → i = d) ∧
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
      · have pos : 0 < q*s+1 := by omega
        refine ⟨⟨0,pos⟩, ?_, ?_⟩
        · intro i eq
          cases eq
        · intro i eq
          cases eq
    obtain ⟨d,hdA,hdB⟩ := d
    obtain ⟨C,hi,hC⟩ := hostCardCopy (q := q) (s := s) (X := X) d
    have ha : a ∉ C.carrier := by
      rcases a with x|x
      · simpa [hdA x rfl] using hC
      · exact hi x
    have hb : b ∉ C.carrier := by
      rcases b with x|x
      · simpa [hdB x rfl] using hC
      · exact hi x
    let D : Copy (Insert A a b) (TransArc q) s :=
      ⟨C.part,C.size,C.disjoint,fun i j ne x hx y hy =>
        ⟨fun HH => HH.elim (fun h => (C.cross i j ne x hx y hy).mp h)
          (fun h => (ha (h.1 ▸ C.part_subset i hx)).elim),
         fun HH => Or.inl ((C.cross i j ne x hx y hy).mpr HH)⟩⟩
    exact ⟨D,a,b,Or.inr ⟨rfl,rfl⟩,ha,hb⟩

theorem transitive_host_arcs (r : ℕ) (X : Type*) [Fintype X] [DecidableEq X] :
    (arcs (TransitiveHost r X)).card = (r+1).choose 2 := by
  classical
  let e : (Fin (r+1) × Fin (r+1)) ↪ ((Fin (r+1) ⊕ X) × (Fin (r+1) ⊕ X)) :=
    ⟨fun p => (Sum.inl p.1,Sum.inl p.2),fun x y h => (Prod.ext
      (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h)))⟩
  have eq : arcs (TransitiveHost r X) = (arcs (TransArc (r+1))).map e := by
    ext xy
    constructor
    · rcases xy with ⟨x,y⟩
      rcases x with a|a <;> rcases y with b|b <;> intro hx
      · exact Finset.mem_map.mpr ⟨(a,b),mem_arcs.mpr ((mem_arcs (A := TransitiveHost r X)).mp hx),rfl⟩
      · exact False.elim (mem_arcs.mp hx)
      · exact False.elim (mem_arcs.mp hx)
      · exact False.elim (mem_arcs.mp hx)
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact mem_arcs.mpr ((mem_arcs (A := TransArc (r+1))).mp hp)
  rw [eq,Finset.card_map,tournament_arcs (transArc_tournament _),Fintype.card_fin]

end OrientedBlowup


namespace OrientedBlowup

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {A : W → W → Prop} {q s : ℕ}

omit [DecidableEq W] in
private theorem activeCount_eq_actives (A : W → W → Prop) :
    Fintype.card (Active A) = (actives A).card := by
  classical
  let e : Active A ≃ ↥(actives A) :=
    { toFun := fun x => ⟨x.1,mem_actives.mpr x.2⟩
      invFun := fun x => ⟨x.1,mem_actives.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

omit [Fintype W] [DecidableEq W] in
private theorem activeOrient (hA : Oriented A) : Oriented (activeArc A) :=
  ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩

private theorem transitive_active_tournament (hA : Oriented A) (hsat : LiteralSat A (TransArc q) s)
    (hq : 2 ≤ q) (hs : 2 ≤ s) (hsize : Fintype.card (Active A) = q*s+1) :
    Complete (activeArc A) := by
  classical
  intro a b hab
  by_contra hb
  have ne : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
  obtain ⟨C,u,v,huv,hu,hv⟩ := hsat.2 a.1 b.1 ne hb
  have hQ := (transArc_tournament q).2
  have hq' : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  have old {x y : W} (hxy : Insert A a.1 b.1 x y) :
      x ∈ actives A ∧ y ∈ actives A := by
    rcases hxy with hxy | ⟨rfl,rfl⟩
    · exact ⟨mem_actives.mpr ⟨y,Or.inl hxy⟩,mem_actives.mpr ⟨x,Or.inr hxy⟩⟩
    · exact ⟨mem_actives.mpr a.2,mem_actives.mpr b.2⟩
  have sub : C.carrier ⊆ actives A := by
    intro x hx
    obtain ⟨y,z,_,hy,_⟩ := C.two_neighbors hQ hs hq' hx
    exact hy.elim (fun h => (old h).1) (fun h => (old h).2)
  have nuv : u ≠ v := by
    intro h
    rcases huv with _ | ⟨h1,h2⟩
    · exact hA.1 u (h.symm ▸ ‹A u v›)
    · exact ne (h1.symm.trans (h.trans h2))
  have sub2 : insert u (insert v C.carrier) ⊆ actives A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (old huv).1
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (old huv).2
    · exact sub hx
  have hh := Finset.card_le_card sub2
  rw [Finset.card_insert_of_notMem (by simp [nuv,hu]), Finset.card_insert_of_notMem hv,
    C.carrier_size,Fintype.card_fin,← activeCount_eq_actives,hsize] at hh
  omega

private theorem active_enough (h : CoreRules A (TransArc q) s)
    (C : Copy A (TransArc q) s) (hq : 0 < q) (hs : 0 < s) :
    q*s < Fintype.card W := by
  classical
  have le : q*s ≤ Fintype.card W := by
    simpa [C.carrier_size] using Finset.card_le_univ C.carrier
  by_contra hn
  have eq : Fintype.card W = q*s := by omega
  have pos : 0 < Fintype.card W := eq.symm ▸ Nat.mul_pos hq hs
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨D,hd⟩ := h.avoid x
  have univ : D.carrier = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,D.carrier_size,Fintype.card_fin,eq]
  exact hd (by simp [univ])

private theorem cyclic_two_count_ge (s : ℕ) (hs : 2 ≤ s) :
    (2*s+1).choose 2 ≤ 3*(s*s) := by
  rw [Nat.choose_two_right]
  have h : (2*s+1)*(2*s+1-1) = ((2*s+1)*s)*2 := by
    rw [Nat.add_sub_cancel]
    ring
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have he : 2*s+1 ≤ 3*s := by omega
  exact (Nat.mul_le_mul_right s he).trans_eq (by ring)

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Literal lower bound conditional only on the active missing-component
    packet. This packet is the remaining graph-theoretic input. -/
theorem transitive_literal_lower_components (hA : Oriented A)
    (hSat : LiteralSat A (TransArc q) s) (hq : 2 ≤ q) (hs : 2 ≤ s)
    {a b : W} (hab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b)
    {f : Active A → J} (hr : TransitiveComponentRules (activeArc A) f q s) :
    (q*s+1).choose 2 ≤ (arcs A).card := by
  classical
  have hQ := (transArc_tournament q).2
  have hq' : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  obtain ⟨⟨C⟩,hc⟩ := sat_core_rules hQ hs hq' hSat hab ha hb
  let t := Fintype.card (Active A) - q*s
  have low := active_enough hc C (by omega : 0 < q) (by omega : 0 < s)
  have ht : 0 < t := by dsimp [t]; omega
  have hsize : Fintype.card (Active A) = q*s+t := by dsimp [t]; omega
  rw [← arc_count_active A]
  rcases transitive_core_component_bridge (activeOrient hA) hc hr hq hs ht hsize with h | h
  · have eq : Fintype.card (Active A) = q*s+1 := by omega
    rw [tournament_arcs ⟨activeOrient hA,transitive_active_tournament hA hSat hq hs eq⟩,eq]
  · obtain ⟨q2,_,g,_,_,budget⟩ := h
    rw [budget,q2]
    exact cyclic_two_count_ge s hs

omit [Fintype J] [DecidableEq J] in
theorem transitive_literal_upper_order (hq : 2 ≤ q) (hs : 2 ≤ s)
    (n : ℕ) (hn : q*s+1 ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ LiteralSat B (TransArc q) s ∧
      (arcs B).card = (q*s+1).choose 2 := by
  classical
  let X := Fin (n-(q*s+1))
  let A := TransitiveHost (q*s) X
  have hCard : Fintype.card (Fin (q*s+1) ⊕ X) = n := by simp [X]; omega
  let e : (Fin (q*s+1) ⊕ X) ≃ Fin n := Fintype.equivFinOfCardEq hCard
  exact ⟨relabel e A,relabel_oriented e (transitiveHost_oriented _ _),
    relabel_sat e (transitive_host_sat hq hs),
    (relabel_count e).trans (transitive_host_arcs _ _)⟩

omit [Fintype J] [DecidableEq J] in
/-- Exact eventual value, conditional on constructing the active component
    packet for any two-isolate saturated host of this order. -/
theorem transitive_exact_at_order_components (hq : 2 ≤ q) (hs : 2 ≤ s)
    (n : ℕ) (hn : q*s+1 ≤ n) (large : 2*(q*s+1).choose 2+2 ≤ n)
    (pack : ∀ B : Fin n → Fin n → Prop, Oriented B → LiteralSat B (TransArc q) s →
      ∀ a b, a ≠ b → Isolated B a → Isolated B b →
      ∃ k : ℕ, ∃ f : Active B → Fin k, TransitiveComponentRules (activeArc B) f q s) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ LiteralSat B (TransArc q) s ∧
      (arcs B).card = (q*s+1).choose 2 ∧
      ∀ D : Fin n → Fin n → Prop, Oriented D → LiteralSat D (TransArc q) s →
        (q*s+1).choose 2 ≤ (arcs D).card := by
  obtain ⟨B,hB,hSat,hcount⟩ := transitive_literal_upper_order hq hs n hn
  refine ⟨B,hB,hSat,hcount,?_⟩
  intro D hD hDS
  by_contra bad
  have sz : 2*(arcs D).card+2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large sz
  obtain ⟨k,f,hf⟩ := pack D hD hDS a b hab ha hb
  exact bad (transitive_literal_lower_components hD hDS hq hs hab ha hb hf)

end OrientedBlowup

