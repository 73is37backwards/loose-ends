module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_foundation

@[expose] public section

-- Replay after LiteralLinearUpper. Two explicit C3(s,s,u)+e witnesses; no necessity.

namespace OrientedBlowup

abbrev TwoHighCore (s : ℕ) := Fin 3 × Fin s

def twoHighWeight (s u : ℕ) (i : Fin 3) : ℕ := if i = 2 then u else s

def twoHighCoreArc {s : ℕ} (fill : Bool) (x y : TwoHighCore s) : Prop :=
  triangleArc x.1 y.1 ∨ (fill = true ∧ x.1 = y.1 ∧ x.2 < y.2)

def padArc {V : Type*} (A : V → V → Prop) (X : Type*) : V ⊕ X → V ⊕ X → Prop
  | .inl x, .inl y => A x y
  | _, _ => False

abbrev TwoHighHost {s : ℕ} (fill : Bool) (X : Type*) :=
  padArc (twoHighCoreArc (s := s) fill) X

theorem twoHighWeight_sum (s u : ℕ) : (∑ i, twoHighWeight s u i) = 2*s+u := by
  rw [Fin.sum_univ_three]
  simp [twoHighWeight]
  omega

theorem twoHighCore_oriented (s : ℕ) (f : Bool) : Oriented (twoHighCoreArc (s := s) f) := by
  constructor
  · intro x h
    rcases h with h|⟨_,_,h⟩
    · exact triangleArc_irrefl _ h
    · exact (lt_irrefl _ h)
  · intro x y h h'
    rcases h with h|⟨_,e,h⟩
    · rcases h' with h'|⟨_,e,_⟩
      · exact triangleArc_asymm _ _ h h'
      · exact triangleArc_irrefl _ (e ▸ h)
    · rcases h' with h'|⟨_,_,h'⟩
      · exact triangleArc_irrefl _ (e ▸ h')
      · exact (not_lt_of_ge h.le) h'

theorem twoHighCore_tournament (s : ℕ) : Tournament (twoHighCoreArc (s := s) true) := by
  refine ⟨twoHighCore_oriented s true, ?_⟩
  intro x y e
  by_cases h : x.1 = y.1
  · have ne : x.2 ≠ y.2 := fun hh => e (Prod.ext h hh)
    rcases lt_or_gt_of_ne ne with a|a
    · exact Or.inl (Or.inr ⟨rfl,h,a⟩)
    · exact Or.inr (Or.inr ⟨rfl,h.symm,a⟩)
  · rcases triangleArc_complete _ _ h with hh|hh
    · exact Or.inl (Or.inl hh)
    · exact Or.inr (Or.inl hh)

theorem padArc_oriented {V : Type*} {A : V → V → Prop} (X : Type*)
    (h : Oriented A) : Oriented (padArc A X) := by
  constructor
  · intro x
    cases x with
    | inl a => exact h.1 a
    | inr b => simp [padArc]
  · intro x y
    cases x <;> cases y <;> simp [padArc]
    exact h.2 _ _

def twoHighPlace {s : ℕ} (X : Type*) (i : Fin 3) : Fin s ↪ TwoHighCore s ⊕ X :=
  ⟨fun x => .inl (i,x), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

private theorem twoHighPart_mem {s : ℕ} {X : Type*} [DecidableEq X] (i : Fin 3)
    {z : TwoHighCore s ⊕ X} :
    z ∈ (Finset.univ : Finset (Fin s)).map (twoHighPlace X i) ↔
      ∃ p : Fin s, z = Sum.inl (i,p) := by
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
    exact ⟨p,hp.symm⟩
  · rintro ⟨p,rfl⟩
    exact Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩

private theorem pad_mem_core {s : ℕ} {f : Bool} {X : Type*} [DecidableEq X]
    {w : Fin 3 → ℕ} (hw : ∀ i, 2 ≤ w i)
    (C : WeightedCopy (TwoHighHost (s := s) f X) triangleArc w)
    {z : TwoHighCore s ⊕ X} (hz : z ∈ C.carrier) : ∃ p : TwoHighCore s, z = Sum.inl p := by
  obtain ⟨y,h⟩ := C.member_active hw hz
  cases z with
  | inl x => exact ⟨x,rfl⟩
  | inr x => cases y <;> simp [Adj,padArc] at h

private theorem twoHigh_rigid_partition {s : ℕ} {f : Bool} {X : Type*} [DecidableEq X]
    {w : Fin 3 → ℕ} (hw : ∀ i, 2 ≤ w i) (hsize : 2*s < ∑ i,w i)
    (C : WeightedCopy (TwoHighHost (s := s) f X) triangleArc w) :
    ∃ P : Partition (fun x y : ↥C.carrier => TwoHighHost f X x.1 y.1) triangleArc,
      ∀ x : ↥C.carrier, ∀ p : TwoHighCore s, x.1 = Sum.inl p → P.label x = p.1 := by
  classical
  let coord : ↥C.carrier → TwoHighCore s := fun x => Classical.choose (pad_mem_core hw C x.2)
  have coord_eq (x : ↥C.carrier) : x.1 = Sum.inl (coord x) :=
    Classical.choose_spec (pad_mem_core hw C x.2)
  have coord_inj : Function.Injective coord := by
    intro x y eq
    exact Subtype.ext ((coord_eq x).trans (eq ▸ (coord_eq y).symm))
  have onto : Function.Surjective (fun x => (coord x).1) := by
    intro i
    by_contra absent
    have hni (x : ↥C.carrier) : (coord x).1 ≠ i := fun h => absent ⟨x,h⟩
    let proj (x : ↥C.carrier) : {j : Fin 3 // j ≠ i} × Fin s :=
      (⟨(coord x).1,hni x⟩,(coord x).2)
    have proj_inj : Function.Injective proj := by
      intro a b h
      apply coord_inj
      exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z : {j : Fin 3 // j ≠ i} × Fin s => z.2) h)
    have ni : Fintype.card {j : Fin 3 // j ≠ i} = 2 := by
      fin_cases i <;> decide
    have cnt := Fintype.card_le_of_injective proj proj_inj
    rw [Fintype.card_coe,C.carrier_size,Fintype.card_prod,ni,Fintype.card_fin] at cnt
    exact (not_lt_of_ge cnt) hsize
  refine ⟨{label := fun x => (coord x).1, onto := onto, cross := ?_}, ?_⟩
  · intro x y hxy
    rw [coord_eq x, coord_eq y]
    simp [padArc, twoHighCoreArc, hxy]
  · intro x p hy
    exact congrArg Prod.fst (Sum.inl.inj ((coord_eq x).symm.trans hy))

/-- If all host blocks are needed, each pattern class embeds in one block,
even with arbitrary extra arcs inside (here either no arcs or linear order). -/
theorem twoHigh_host_parts_align {s : ℕ} {f : Bool} {X : Type*} [DecidableEq X]
    {w : Fin 3 → ℕ} (hw : ∀ i, 2 ≤ w i) (hsize : 2*s < ∑ i,w i)
    (C : WeightedCopy (TwoHighHost (s := s) f X) triangleArc w) :
    ∀ i, ∃ j : Fin 3, ∀ z ∈ C.carrier,
      (z ∈ C.part i ↔ ∃ p : Fin s, z = Sum.inl (j,p)) := by
  classical
  obtain ⟨P,hP⟩ := twoHigh_rigid_partition hw hsize C
  have surv : ∀ i, C.Survives C.carrier i := by
    intro i
    have hpos : 0 < (C.part i).card := by rw [C.size]; have := hw i; omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x,C.part_subset i hx,hx⟩
  let D := C.partitionOn C.carrier (Finset.Subset.rfl) surv
  intro i
  obtain ⟨x,hcx,hpx⟩ := surv i
  let x' : ↥C.carrier := ⟨x,hcx⟩
  have lx : D.label x' = i :=
    C.unique_part (C.indexOn_mem C.carrier (Finset.Subset.rfl) x') hpx
  refine ⟨P.label x', fun z hz => ?_⟩
  let y : ↥C.carrier := ⟨z,hz⟩
  have rig : P.label x' = P.label y ↔ D.label x' = D.label y :=
    partition_rigid P D triangleArc_prime triangleArc_mixed
  constructor
  · intro hi
    have ly : D.label y = i :=
      C.unique_part (C.indexOn_mem C.carrier (Finset.Subset.rfl) y) hi
    have e := rig.mpr (lx.trans ly.symm)
    obtain ⟨p,hp⟩ := pad_mem_core hw C hz
    refine ⟨p.2,?_⟩
    have f : P.label x' = p.1 := e.trans (hP y p hp)
    rw [f,hp]
  · rintro ⟨p,hp⟩
    have e : P.label x' = P.label y := (hP y _ hp).symm
    have hd : D.label y = i := (rig.mp e).symm.trans lx
    exact hd ▸ (C.indexOn_mem C.carrier (Finset.Subset.rfl) y)

end OrientedBlowup


namespace OrientedBlowup

private theorem twoHigh_weight_ge {s u : ℕ} (h : 2 ≤ u) (h' : u ≤ s) :
    ∀ i, 2 ≤ twoHighWeight s u i := by
  intro i
  simp only [twoHighWeight]
  split <;> omega

private theorem twoHigh_core_full_class {s u : ℕ} {X : Type*} [DecidableEq X] (f : Bool)
    (hu : 2 ≤ u) (hus : u ≤ s)
    (C : WeightedCopy (TwoHighHost (s := s) f X) triangleArc (twoHighWeight s u))
    (i : Fin 3) (hi : i ≠ 2) :
    ∃ j, C.part i = (Finset.univ : Finset (Fin s)).map (twoHighPlace X j) := by
  classical
  have cnt : 2*s < ∑ i, twoHighWeight s u i := by rw [twoHighWeight_sum]; omega
  obtain ⟨j,hj⟩ := twoHigh_host_parts_align (twoHigh_weight_ge hu hus) cnt C i
  refine ⟨j,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    exact (twoHighPart_mem j).mpr ((hj z (C.part_subset i hz)).mp hz)
  · rw [C.size, twoHighWeight, ite_eq_right hi, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem twoHigh_independent_no_plus {s u : ℕ} (X : Type*) [DecidableEq X]
    (hu : 2 ≤ u) (hus : u ≤ s) :
    ¬ WeightedTrianglePlusCopy (TwoHighHost (s := s) false X) (twoHighWeight s u) := by
  classical
  rintro ⟨C,x,y,hxy,hx,hy⟩
  obtain ⟨j,hj⟩ := twoHigh_core_full_class false hu hus C 0 (by decide)
  obtain ⟨k,hk⟩ := twoHigh_core_full_class false hu hus C 1 (by decide)
  have jk : j ≠ k := by
    intro e
    have spos : 0 < s := by omega
    let x0 : TwoHighCore s ⊕ X := Sum.inl (j,⟨0,spos⟩)
    have h0 : x0 ∈ C.part 0 := by rw [hj]; exact (twoHighPart_mem j).mpr ⟨_,rfl⟩
    have h1 : x0 ∈ C.part 1 := by rw [hk, ← e]; exact (twoHighPart_mem j).mpr ⟨_,rfl⟩
    exact (by decide : (0 : Fin 3) ≠ 1) (C.unique_part h0 h1)
  have notj {a : TwoHighCore s} (ha : (Sum.inl a : TwoHighCore s ⊕ X) ∉ C.carrier) :
      a.1 ≠ j := by
    intro e
    apply ha
    apply C.part_subset 0
    rw [hj]
    exact (twoHighPart_mem j).mpr ⟨a.2, by rw [← e]⟩
  have notk {a : TwoHighCore s} (ha : (Sum.inl a : TwoHighCore s ⊕ X) ∉ C.carrier) :
      a.1 ≠ k := by
    intro e
    apply ha
    apply C.part_subset 1
    rw [hk]
    exact (twoHighPart_mem k).mpr ⟨a.2, by rw [← e]⟩
  rcases x with a|a <;> rcases y with b|b
  · have eq : a.1 = b.1 :=
      (by decide : ∀ i j x y : Fin 3, i ≠ j → x ≠ i → x ≠ j → y ≠ i → y ≠ j → x = y)
        j k a.1 b.1 jk (notj hx) (notk hx) (notj hy) (notk hy)
    simp [padArc,twoHighCoreArc,eq,triangleArc_irrefl] at hxy
  · exact hxy
  · exact hxy
  · exact hxy

private def twoHighLeft {s : ℕ} (X : Type*) : TwoHighCore s ↪ TwoHighCore s ⊕ X :=
  ⟨Sum.inl,Sum.inl_injective⟩

theorem twoHigh_tournament_no_plus {s u : ℕ} (X : Type*) [DecidableEq X]
    (hu : 2 ≤ u) (hus : u+1 = s) :
    ¬ WeightedTrianglePlusCopy (TwoHighHost (s := s) true X) (twoHighWeight s u) := by
  classical
  rintro ⟨C,x,y,hxy,hx,hy⟩
  let L : Finset (TwoHighCore s ⊕ X) := Finset.univ.map (twoHighLeft X)
  have card : L.card = 3*s := by
    simp [L,Fintype.card_prod]
  have sub : C.carrier ⊆ L := by
    intro z hz
    obtain ⟨a,rfl⟩ := pad_mem_core (twoHigh_weight_ge hu (by omega)) C hz
    exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hne : x ≠ y := by
    rintro rfl
    exact (padArc_oriented X (twoHighCore_oriented s true)).1 _ hxy
  have where_x : x ∈ L := by
    cases x with
    | inl a => exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    | inr a => cases y <;> exact False.elim hxy
  have where_y : y ∈ L := by
    cases y with
    | inl a => exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    | inr a => cases x <;> exact False.elim hxy
  have hsub : insert x (insert y C.carrier) ⊆ L :=
    Finset.insert_subset_iff.mpr ⟨where_x,Finset.insert_subset_iff.mpr ⟨where_y,sub⟩⟩
  have hnew : x ∉ insert y C.carrier := by simp [hne,hx]
  have H := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnew,Finset.card_insert_of_notMem hy,
    C.carrier_size,twoHighWeight_sum,card] at H
  omega

private def twoHighCopyOfParts {s u : ℕ} (f : Bool) (X : Type*) [DecidableEq X]
    (d : Fin 3) (P : Fin 3 → Finset (Fin s)) (hP : ∀ i, (P i).card = twoHighWeight s u i) :
    WeightedCopy (TwoHighHost (s := s) f X) triangleArc (twoHighWeight s u) where
  part i := (P i).map (twoHighPlace X (triangleRotate d i))
  size i := (Finset.card_map _).trans (hP i)
  disjoint i j hn := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,h⟩ := Finset.mem_map.mp hy
    have e : triangleRotate d j = triangleRotate d i :=
      congrArg Prod.fst (Sum.inl.inj h)
    exact hn ((triangleRotate_injective d e).symm)
  cross i j hn x hx y hy := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    have hne : triangleRotate d i ≠ triangleRotate d j :=
      fun h => hn (triangleRotate_injective d h)
    change (triangleArc (triangleRotate d i) (triangleRotate d j) ∨
      (f = true ∧ triangleRotate d i = triangleRotate d j ∧ a < b)) ↔ triangleArc i j
    simp only [hne,false_and,and_false,or_false]
    exact triangleRotate_preserves d i j

theorem twoHigh_avoidance {s u : ℕ} (f : Bool) (X : Type*) [DecidableEq X]
    (j : Fin 3) (B : Finset (Fin s)) (hB : u + B.card ≤ s) :
    ∃ C : WeightedCopy (TwoHighHost (s := s) f X) triangleArc (twoHighWeight s u),
      (∀ a : X, Sum.inr a ∉ C.carrier) ∧
      (∀ p ∈ B, (Sum.inl (j,p) : TwoHighCore s ⊕ X) ∉ C.carrier) := by
  classical
  obtain ⟨d,hd⟩ := triangleRotate_can_match 2 j
  have enough : u ≤ ((Finset.univ : Finset (Fin s)) \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,hT,cT⟩ := Finset.exists_subset_card_eq enough
  let P (i : Fin 3) : Finset (Fin s) := if i=2 then T else Finset.univ
  have hP (i : Fin 3) : (P i).card = twoHighWeight s u i := by
    by_cases h : i=2 <;> simp [P,twoHighWeight,h,cT]
  let C := twoHighCopyOfParts f X d P hP
  refine ⟨C,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := C.mem_carrier.mp ha
    obtain ⟨p,_,hc⟩ := Finset.mem_map.mp hi
    cases hc
  · intro p hp h
    obtain ⟨i,hi⟩ := C.mem_carrier.mp h
    obtain ⟨q,hq,hc⟩ := Finset.mem_map.mp hi
    have e : (triangleRotate d i,q) = (j,p) := Sum.inl.inj hc
    have ei : i = 2 := triangleRotate_injective d ((congrArg Prod.fst e).trans hd.symm)
    have eq : q = p := congrArg Prod.snd e
    have hqt : q ∈ T := by simpa [P,ei] using hq
    exact (Finset.mem_sdiff.mp (hT hqt)).2 (eq ▸ hp)

private theorem twoHigh_add_from_avoid {s u : ℕ} {f : Bool} {X : Type*} [DecidableEq X]
    (C : WeightedCopy (TwoHighHost (s := s) f X) triangleArc (twoHighWeight s u))
    {a b : TwoHighCore s ⊕ X} (ha : a ∉ C.carrier) (hb : b ∉ C.carrier) :
    WeightedTrianglePlusCopy (Insert (TwoHighHost (s := s) f X) a b) (twoHighWeight s u) := by
  let D : WeightedCopy (Insert (TwoHighHost (s := s) f X) a b) triangleArc (twoHighWeight s u) :=
    ⟨C.part,C.size,C.disjoint,fun i j ne x hx y hy =>
      ⟨fun h => h.elim (fun h => (C.cross i j ne x hx y hy).mp h)
        (fun h => (ha (h.1 ▸ C.part_subset i hx)).elim),
       fun h => Or.inl ((C.cross i j ne x hx y hy).mpr h)⟩⟩
  exact ⟨D,a,b,Or.inr ⟨rfl,rfl⟩,ha,hb⟩

theorem twoHigh_missing_insert {s u : ℕ} (f : Bool) (X : Type*) [DecidableEq X]
    (hgap : if f then u+1 ≤ s else u+2 ≤ s)
    (a b : TwoHighCore s ⊕ X) (hab : a ≠ b) (h : ¬ Adj (TwoHighHost (s := s) f X) a b) :
    WeightedTrianglePlusCopy (Insert (TwoHighHost (s := s) f X) a b) (twoHighWeight s u) := by
  classical
  have g : u+1 ≤ s := by cases f <;> simp at hgap <;> omega
  rcases a with a|a <;> rcases b with b|b
  · cases f with
    | false =>
      have eq : a.1 = b.1 := by
        by_contra hn
        rcases triangleArc_complete _ _ hn with ha | hb
        · exact h (Or.inl (Or.inl ha))
        · exact h (Or.inr (Or.inl hb))
      let B : Finset (Fin s) := {a.2,b.2}
      have cap : B.card ≤ 2 := Finset.card_le_two
      simp only [Bool.false_eq_true, ite_false] at hgap
      obtain ⟨C,_,hc⟩ := twoHigh_avoidance (u := u) false X a.1 B (by omega)
      exact twoHigh_add_from_avoid C (hc a.2 (by simp [B]))
        (by simpa only [eq] using hc b.2 (by simp [B]))
    | true =>
      have hn : a ≠ b := fun he => hab (congrArg Sum.inl he)
      exact (h ((twoHighCore_tournament s).2 _ _ hn)).elim
  · obtain ⟨C,hiso,hc⟩ := twoHigh_avoidance (u := u) f X a.1 {a.2} (by simpa using g)
    exact twoHigh_add_from_avoid C (hc a.2 (by simp)) (hiso b)
  · obtain ⟨C,hiso,hc⟩ := twoHigh_avoidance (u := u) f X b.1 {b.2} (by simpa using g)
    exact twoHigh_add_from_avoid C (hiso a) (hc b.2 (by simp))
  · obtain ⟨C,hiso,_⟩ := twoHigh_avoidance (s := s) (u := u) f X 0 ∅ (by simp; omega)
    exact twoHigh_add_from_avoid C (hiso a) (hiso b)

theorem twoHigh_independent_sat {s u : ℕ} (X : Type*) [DecidableEq X]
    (hu : 2 ≤ u) (hgap : u+2 ≤ s) :
    Oriented (TwoHighHost (s := s) false X) ∧
    WeightedTriangleLiteralSat (TwoHighHost (s := s) false X) (twoHighWeight s u) :=
  ⟨padArc_oriented X (twoHighCore_oriented s false),twoHigh_independent_no_plus X hu (by omega),
    twoHigh_missing_insert false X hgap⟩

theorem twoHigh_tournament_sat {s u : ℕ} (X : Type*) [DecidableEq X] (hu : 2 ≤ u)
    (hgap : u+1 = s) :
    Oriented (TwoHighHost (s := s) true X) ∧
    WeightedTriangleLiteralSat (TwoHighHost (s := s) true X) (twoHighWeight s u) :=
  ⟨padArc_oriented X (twoHighCore_oriented s true),twoHigh_tournament_no_plus X hu hgap,
    twoHigh_missing_insert true X (by simpa using hgap.le)⟩

end OrientedBlowup


namespace OrientedBlowup

theorem padArc_count {V : Type*} (A : V → V → Prop) (X : Type*)
    [Fintype V] [Fintype X] : (arcs (padArc A X)).card = (arcs A).card := by
  classical
  let e : (V × V) ↪ ((V ⊕ X) × (V ⊕ X)) :=
    ⟨fun p => (Sum.inl p.1,Sum.inl p.2),fun _ _ h => Prod.ext
      (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))⟩
  have eq : arcs (padArc A X) = (arcs A).map e := by
    ext xy
    constructor
    · rcases xy with ⟨x,y⟩
      rcases x with a|a <;> rcases y with b|b <;> intro hx
      · exact Finset.mem_map.mpr ⟨(a,b),mem_arcs.mpr ((mem_arcs (A := padArc A X)).mp hx),rfl⟩
      · exact False.elim (mem_arcs.mp hx)
      · exact False.elim (mem_arcs.mp hx)
      · exact False.elim (mem_arcs.mp hx)
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact mem_arcs.mpr ((mem_arcs (A := A)).mp hp)
  rw [eq,Finset.card_map]

theorem twoHigh_independent_arcs (s : ℕ) (X : Type*) [Fintype X] :
    (arcs (TwoHighHost (s := s) false X)).card = 3*s^2 := by
  classical
  rw [padArc_count]
  have fibres (i : Fin 3) :
      ((Finset.univ : Finset (TwoHighCore s)).filter (fun x => x.1 = i)).card = s := by
    have e : (Finset.univ : Finset (TwoHighCore s)).filter (fun x => x.1 = i) =
        ({i} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin s)) := by
      ext z
      rcases z with ⟨a,b⟩
      simp [eq_comm]
    rw [e,Finset.card_product,Finset.card_singleton,Finset.card_univ,Fintype.card_fin,one_mul]
  have h := quotient_count (A := twoHighCoreArc (s := s) false) (R := triangleArc)
    Prod.fst (by intro x y; simp [twoHighCoreArc]) fibres
  rw [h,tournament_arcs triangleArc_tournament,Fintype.card_fin]
  simp [pow_two]

theorem twoHigh_tournament_arcs (s : ℕ) (X : Type*) [Fintype X] :
    (arcs (TwoHighHost (s := s) true X)).card = (3*s).choose 2 := by
  rw [padArc_count,tournament_arcs (twoHighCore_tournament s)]
  simp [Fintype.card_prod]

private noncomputable def twoHighOrderIso (s n : ℕ) (hn : 3*s ≤ n) :
    (TwoHighCore s ⊕ Fin (n-3*s)) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod]; omega)

theorem weighted_two_high_independent_witness {s u n : ℕ} (hu : 2 ≤ u)
    (hgap : u+2 ≤ s) (hn : 3*s ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧
      WeightedTriangleLiteralSat B (twoHighWeight s u) ∧ (arcs B).card = 3*s^2 := by
  classical
  let e := twoHighOrderIso s n hn
  obtain ⟨hO,hS⟩ := twoHigh_independent_sat (Fin (n-3*s)) hu hgap
  exact ⟨relabel e _,relabel_oriented e hO,weighted_relabel_sat e hS,
    (relabel_count e).trans (twoHigh_independent_arcs s _)⟩

theorem weighted_two_high_tournament_witness {s u n : ℕ} (hu : 2 ≤ u)
    (hgap : u+1 = s) (hn : 3*s ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧
      WeightedTriangleLiteralSat B (twoHighWeight s u) ∧ (arcs B).card = (3*s).choose 2 := by
  classical
  let e := twoHighOrderIso s n hn
  obtain ⟨hO,hS⟩ := twoHigh_tournament_sat (Fin (n-3*s)) hu hgap
  exact ⟨relabel e _,relabel_oriented e hO,weighted_relabel_sat e hS,
    (relabel_count e).trans (twoHigh_tournament_arcs s _)⟩

end OrientedBlowup

