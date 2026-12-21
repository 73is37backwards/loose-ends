module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_high_witness

@[expose] public section

-- Replay after TwoHighWitness. The normalized low-repeat exceptional witness (2u,u,u).

namespace OrientedBlowup

def cyclicFiveArc (i j : Fin 5) : Prop :=
  (j.val + 5 - i.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 2

instance cyclicFiveArc_decidable (i j : Fin 5) : Decidable (cyclicFiveArc i j) :=
  inferInstanceAs (Decidable ((j.val + 5 - i.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 2))

theorem cyclicFiveArc_tournament : Tournament cyclicFiveArc := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (by decide : ∀ i, ¬ cyclicFiveArc i i)
  · exact (by decide : ∀ i j, cyclicFiveArc i j → ¬ cyclicFiveArc j i)
  · exact (by decide : ∀ i j, i ≠ j → cyclicFiveArc i j ∨ cyclicFiveArc j i)

private theorem cyclicFive_finite_modules :
    ∀ M : Finset (Fin 5),
      (∀ k ∉ M, ∀ a ∈ M, ∀ b ∈ M, cyclicFiveArc k a ↔ cyclicFiveArc k b) →
        M.card ≤ 1 ∨ M = Finset.univ := by decide

theorem cyclicFiveArc_prime : IsPrime cyclicFiveArc := by
  classical
  intro M hm
  let L := M.toFinset
  have prop : ∀ k ∉ L, ∀ a ∈ L, ∀ b ∈ L, cyclicFiveArc k a ↔ cyclicFiveArc k b :=
    fun k hk a ha b hb => hm k (by simpa [L] using hk) a (by simpa [L] using ha)
      b (by simpa [L] using hb)
  rcases cyclicFive_finite_modules L prop with h|h
  · left
    intro x hx y hy
    exact Finset.card_le_one.mp h x (by simpa [L] using hx) y (by simpa [L] using hy)
  · right
    apply Set.eq_univ_of_forall
    intro x
    have hh : x ∈ L := by rw [h]; exact Finset.mem_univ _
    simpa [L] using hh

def cyclicFiveRotate (d p : Fin 5) : Fin 5 :=
  ⟨(p.val + d.val) % 5, Nat.mod_lt _ (by decide)⟩

theorem cyclicFiveRotate_injective (d : Fin 5) : Function.Injective (cyclicFiveRotate d) :=
  (by decide : ∀ d p q, cyclicFiveRotate d p = cyclicFiveRotate d q → p = q) d

theorem cyclicFiveRotate_preserves : ∀ d p q : Fin 5,
    cyclicFiveArc (cyclicFiveRotate d p) (cyclicFiveRotate d q) ↔ cyclicFiveArc p q := by decide

theorem cyclicFiveRotate_match_three : ∀ i : Fin 5, ∃ d, cyclicFiveRotate d 3 = i := by decide

abbrev TwoLowCore (u : ℕ) := Fin 5 × Fin u

def twoLowWeight (u : ℕ) (i : Fin 3) : ℕ := if i=0 then 2*u else u

def twoLowCoreArc {u : ℕ} (x y : TwoLowCore u) : Prop := cyclicFiveArc x.1 y.1

abbrev TwoLowHost {u : ℕ} (X : Type*) := padArc (twoLowCoreArc (u := u)) X

theorem twoLowWeight_sum (u : ℕ) : (∑ i, twoLowWeight u i) = 4*u := by
  rw [Fin.sum_univ_three]
  simp [twoLowWeight]
  omega

private theorem twoLowWeight_ge {u : ℕ} (h : 2 ≤ u) : ∀ i, 2 ≤ twoLowWeight u i := by
  intro i
  simp only [twoLowWeight]
  split <;> omega

theorem twoLowCore_oriented (u : ℕ) : Oriented (twoLowCoreArc (u := u)) :=
  ⟨fun x => cyclicFiveArc_tournament.1.1 x.1,
    fun x y => cyclicFiveArc_tournament.1.2 x.1 y.1⟩

def twoLowPlace {u : ℕ} (X : Type*) (i : Fin 5) : Fin u ↪ TwoLowCore u ⊕ X :=
  ⟨fun p => .inl (i,p), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

private theorem twoLow_copy_in_core {u : ℕ} {X : Type*} [DecidableEq X] (hu : 2 ≤ u)
    (C : WeightedCopy (TwoLowHost (u := u) X) triangleArc (twoLowWeight u))
    {z : TwoLowCore u ⊕ X} (hz : z ∈ C.carrier) :
    ∃ p : TwoLowCore u, z = Sum.inl p := by
  obtain ⟨y,h⟩ := C.member_active (twoLowWeight_ge hu) hz
  cases z with
  | inl x => exact ⟨x,rfl⟩
  | inr x => cases y <;> simp [Adj,padArc] at h

private theorem twoLow_copy_class_unique {u : ℕ} {X : Type*} [DecidableEq X]
    (C : WeightedCopy (TwoLowHost (u := u) X) triangleArc (twoLowWeight u))
    {j : Fin 5} {p q : Fin u} {a b : Fin 3}
    (hp : Sum.inl (j,p) ∈ C.part a) (hq : Sum.inl (j,q) ∈ C.part b) : a = b := by
  by_contra hn
  have bad (r t : Fin u) :
      ¬ TwoLowHost X (Sum.inl (j,r)) (Sum.inl (j,t)) :=
    cyclicFiveArc_tournament.1.1 j
  rcases triangleArc_complete a b hn with h | h
  · exact bad p q ((C.cross _ _ hn _ hp _ hq).mpr h)
  · exact bad q p ((C.cross _ _ (fun e => hn e.symm) _ hq _ hp).mpr h)

/-- An all-five-block copy would partition the prime quotient into three classes. -/
theorem twoLow_some_host_part_missed {u : ℕ} {X : Type*} [DecidableEq X] (hu : 2 ≤ u)
    (C : WeightedCopy (TwoLowHost (u := u) X) triangleArc (twoLowWeight u)) :
    ∃ j : Fin 5, ∀ p : Fin u, (Sum.inl (j,p) : TwoLowCore u ⊕ X) ∉ C.carrier := by
  classical
  by_contra h
  push Not at h
  let pts (j : Fin 5) : Fin u := Classical.choose (h j)
  have hpts (j : Fin 5) : Sum.inl (j,pts j) ∈ C.carrier := Classical.choose_spec (h j)
  let f (j : Fin 5) : Fin 3 := Classical.choose (C.mem_carrier.mp (hpts j))
  have hf (j : Fin 5) : Sum.inl (j,pts j) ∈ C.part (f j) :=
    Classical.choose_spec (C.mem_carrier.mp (hpts j))
  have hsurj : Function.Surjective f := by
    intro a
    have hc : 0 < (C.part a).card := by rw [C.size]; have := twoLowWeight_ge hu a; omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hc
    obtain ⟨⟨j,p⟩,rfl⟩ := twoLow_copy_in_core hu C (C.part_subset a hz)
    exact ⟨j,twoLow_copy_class_unique C (hf j) hz⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hi
    have he := Fintype.card_le_of_injective f hi
    simp at he
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨a,b,he,hab⟩ := hnotinj
  let M := {j : Fin 5 | f j = f a}
  have hm : IsModule cyclicFiveArc M := by
    intro k hk x hx y hy
    change f k ≠ f a at hk
    change f x = f a at hx
    change f y = f a at hy
    have nx : f k ≠ f x := hx ▸ hk
    have ny : f k ≠ f y := hy ▸ hk
    have Hx := C.cross _ _ nx _ (hf k) _ (hf x)
    have Hy := C.cross _ _ ny _ (hf k) _ (hf y)
    change cyclicFiveArc k x ↔ triangleArc (f k) (f x) at Hx
    change cyclicFiveArc k y ↔ triangleArc (f k) (f y) at Hy
    rw [hx] at Hx
    rw [hy] at Hy
    exact Hx.trans Hy.symm
  rcases cyclicFiveArc_prime M hm with hh | hh
  · exact hab (hh (show a ∈ M from rfl) (show b ∈ M from he.symm))
  · obtain ⟨c,hc⟩ := exists_ne (f a)
    obtain ⟨j,rfl⟩ := hsurj c
    exact hc (show j ∈ M by rw [hh]; exact Set.mem_univ _)

theorem twoLow_copy_four_full_parts {u : ℕ} {X : Type*} [DecidableEq X] (hu : 2 ≤ u)
    (C : WeightedCopy (TwoLowHost (u := u) X) triangleArc (twoLowWeight u)) :
    ∃ j : Fin 5, ∀ (i : Fin 5) (p : Fin u),
      (Sum.inl (i,p) : TwoLowCore u ⊕ X) ∈ C.carrier ↔ i ≠ j := by
  classical
  obtain ⟨j,hj⟩ := twoLow_some_host_part_missed hu C
  let F : Finset (TwoLowCore u ⊕ X) :=
    (((Finset.univ : Finset (Fin 5)).erase j) ×ˢ (Finset.univ : Finset (Fin u))).map
      ⟨Sum.inl,Sum.inl_injective⟩
  have mem (i : Fin 5) (p : Fin u) :
      (Sum.inl (i,p) : TwoLowCore u ⊕ X) ∈ F ↔ i ≠ j := by
    constructor
    · intro h
      obtain ⟨x,hx,hx'⟩ := Finset.mem_map.mp h
      have ex : x = (i,p) := Sum.inl.inj hx'
      simpa [ex] using (Finset.mem_product.mp hx).1
    · intro h
      exact Finset.mem_map.mpr ⟨(i,p),Finset.mem_product.mpr ⟨by simp [h],Finset.mem_univ _⟩,rfl⟩
  have sub : C.carrier ⊆ F := by
    intro z hz
    obtain ⟨⟨i,p⟩,rfl⟩ := twoLow_copy_in_core hu C hz
    exact (mem i p).mpr (fun e => hj p (e ▸ hz))
  have cF : F.card = 4*u := by
    simp [F,Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ j)]
  have eq : C.carrier = F := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [cF,C.carrier_size,twoLowWeight_sum]
  exact ⟨j,fun i p => by rw [eq]; exact mem i p⟩

theorem twoLow_host_no_plus {u : ℕ} {X : Type*} [DecidableEq X] (hu : 2 ≤ u) :
    ¬ WeightedTrianglePlusCopy (TwoLowHost (u := u) X) (twoLowWeight u) := by
  rintro ⟨C,x,y,hxy,hx,hy⟩
  obtain ⟨j,hj⟩ := twoLow_copy_four_full_parts hu C
  rcases x with a | a <;> rcases y with b | b
  · have ha : a.1 = j := by by_contra hn; exact hx ((hj a.1 a.2).mpr hn)
    have hb : b.1 = j := by by_contra hn; exact hy ((hj b.1 b.2).mpr hn)
    change cyclicFiveArc a.1 b.1 at hxy
    rw [ha,hb] at hxy
    exact cyclicFiveArc_tournament.1.1 _ hxy
  · exact hxy
  · exact hxy
  · exact hxy

end OrientedBlowup


namespace OrientedBlowup

def twoLowSlots (i : Fin 3) : Finset (Fin 5) :=
  if i=0 then {0,1} else if i=1 then {2} else {4}

private theorem twoLowSlots_card : ∀ i, (twoLowSlots i).card = if i=0 then 2 else 1 := by decide

private theorem twoLowSlots_disjoint : ∀ i j : Fin 3, i ≠ j →
    ∀ a ∈ twoLowSlots i, ∀ b ∈ twoLowSlots j, a ≠ b := by decide

private theorem twoLowSlots_cross : ∀ i j : Fin 3, i ≠ j →
    ∀ a ∈ twoLowSlots i, ∀ b ∈ twoLowSlots j, cyclicFiveArc a b ↔ triangleArc i j := by decide

private theorem twoLowSlots_miss_three : ∀ i, (3 : Fin 5) ∉ twoLowSlots i := by decide

def twoLowPart (u : ℕ) (X : Type*) (d p : Fin 5) : Finset (TwoLowCore u ⊕ X) :=
  Finset.univ.map (twoLowPlace X (cyclicFiveRotate d p))

private theorem twoLowPart_disjoint (u : ℕ) (X : Type*) [DecidableEq X] (d : Fin 5)
    {a b : Fin 5} (h : a ≠ b) : Disjoint (twoLowPart u X d a) (twoLowPart u X d b) := by
  rw [Finset.disjoint_left]
  intro z hz h'z
  obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨q,_,h'⟩ := Finset.mem_map.mp h'z
  have hh : cyclicFiveRotate d b = cyclicFiveRotate d a :=
    congrArg Prod.fst (Sum.inl.inj h')
  exact h ((cyclicFiveRotate_injective d hh).symm)

def twoLowCardParts (u : ℕ) (X : Type*) [DecidableEq X] (d : Fin 5) (i : Fin 3) :
    Finset (TwoLowCore u ⊕ X) :=
  (twoLowSlots i).biUnion (twoLowPart u X d)

private theorem twoLow_mem_card_part (u : ℕ) (X : Type*) [DecidableEq X] (d : Fin 5)
    (i : Fin 3) {z : TwoLowCore u ⊕ X} :
    z ∈ twoLowCardParts u X d i ↔
      ∃ a ∈ twoLowSlots i, ∃ p : Fin u, z = Sum.inl (cyclicFiveRotate d a,p) := by
  constructor
  · intro hm
    obtain ⟨a,ha,hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp hm
    exact ⟨a,ha,p,hp.symm⟩
  · rintro ⟨a,ha,p,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩

/-- Deleting quotient vertex 3 leaves cyclic parts {0,1}, {2}, {4}.
Rotations of R5 move the omitted vertex without changing any direction. -/
def twoLowCardCopy (u : ℕ) (X : Type*) [DecidableEq X] (d : Fin 5) :
    WeightedCopy (TwoLowHost (u := u) X) triangleArc (twoLowWeight u) where
  part := twoLowCardParts u X d
  size i := by
    unfold twoLowCardParts
    rw [Finset.card_biUnion (fun a _ b _ h => twoLowPart_disjoint u X d h)]
    simp [twoLowPart,twoLowSlots_card,twoLowWeight, apply_ite (· * u)]
  disjoint i j hn := by
    rw [Finset.disjoint_left]
    intro z h h'
    obtain ⟨a,ha,p,rfl⟩ := (twoLow_mem_card_part u X d i).mp h
    obtain ⟨b,hb,q,hbq⟩ := (twoLow_mem_card_part u X d j).mp h'
    have h' : cyclicFiveRotate d a = cyclicFiveRotate d b :=
      congrArg Prod.fst (Sum.inl.inj hbq)
    exact twoLowSlots_disjoint i j hn a ha b hb (cyclicFiveRotate_injective d h')
  cross i j hn x hx y hy := by
    obtain ⟨a,ha,p,rfl⟩ := (twoLow_mem_card_part u X d i).mp hx
    obtain ⟨b,hb,q,rfl⟩ := (twoLow_mem_card_part u X d j).mp hy
    exact (cyclicFiveRotate_preserves d a b).trans (twoLowSlots_cross i j hn a ha b hb)

theorem twoLowCardCopy_avoids (u : ℕ) (X : Type*) [DecidableEq X] (j : Fin 5) :
    ∃ C : WeightedCopy (TwoLowHost (u := u) X) triangleArc (twoLowWeight u),
      (∀ a : X, Sum.inr a ∉ C.carrier) ∧
      (∀ p : Fin u, Sum.inl (j,p) ∉ C.carrier) := by
  obtain ⟨d,hd⟩ := cyclicFiveRotate_match_three j
  let C := twoLowCardCopy u X d
  refine ⟨C,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := C.mem_carrier.mp ha
    obtain ⟨b,hb,q,e⟩ := (twoLow_mem_card_part u X d i).mp hi
    cases e
  · intro p hp
    obtain ⟨i,hi⟩ := C.mem_carrier.mp hp
    obtain ⟨b,hb,q,e⟩ := (twoLow_mem_card_part u X d i).mp hi
    have e' : j = cyclicFiveRotate d b := congrArg Prod.fst (Sum.inl.inj e)
    have h : (3 : Fin 5) = b := cyclicFiveRotate_injective d (hd.trans e')
    exact twoLowSlots_miss_three i (h.symm ▸ hb)

private theorem twoLow_add_from_avoid {u : ℕ} {X : Type*} [DecidableEq X]
    (C : WeightedCopy (TwoLowHost (u := u) X) triangleArc (twoLowWeight u))
    {a b : TwoLowCore u ⊕ X} (ha : a ∉ C.carrier) (hb : b ∉ C.carrier) :
    WeightedTrianglePlusCopy (Insert (TwoLowHost (u := u) X) a b) (twoLowWeight u) := by
  let D : WeightedCopy (Insert (TwoLowHost (u := u) X) a b) triangleArc (twoLowWeight u) :=
    ⟨C.part,C.size,C.disjoint,fun i j ne x hx y hy =>
      ⟨fun h => h.elim (fun h => (C.cross i j ne x hx y hy).mp h)
        (fun h => (ha (h.1 ▸ C.part_subset i hx)).elim),
       fun h => Or.inl ((C.cross i j ne x hx y hy).mpr h)⟩⟩
  exact ⟨D,a,b,Or.inr ⟨rfl,rfl⟩,ha,hb⟩

theorem twoLow_host_sat (X : Type*) [DecidableEq X] {u : ℕ} (hu : 2 ≤ u) :
    Oriented (TwoLowHost (u := u) X) ∧
    WeightedTriangleLiteralSat (TwoLowHost (u := u) X) (twoLowWeight u) := by
  refine ⟨padArc_oriented X (twoLowCore_oriented u),twoLow_host_no_plus hu,?_⟩
  intro a b _ h
  rcases a with a|a <;> rcases b with b|b
  · have eq : a.1 = b.1 := by
      by_contra hn
      exact h (cyclicFiveArc_tournament.2 _ _ hn)
    obtain ⟨C,_,hb⟩ := twoLowCardCopy_avoids u X a.1
    exact twoLow_add_from_avoid C (hb a.2) (by simpa only [eq] using hb b.2)
  · obtain ⟨C,ha,hb⟩ := twoLowCardCopy_avoids u X a.1
    exact twoLow_add_from_avoid C (hb a.2) (ha b)
  · obtain ⟨C,ha,hb⟩ := twoLowCardCopy_avoids u X b.1
    exact twoLow_add_from_avoid C (ha a) (hb b.2)
  · obtain ⟨C,ha,_⟩ := twoLowCardCopy_avoids u X 0
    exact twoLow_add_from_avoid C (ha a) (ha b)

theorem twoLow_host_arcs (u : ℕ) (X : Type*) [Fintype X] :
    (arcs (TwoLowHost (u := u) X)).card = 10*u^2 := by
  classical
  rw [padArc_count]
  have fibres (i : Fin 5) :
      ((Finset.univ : Finset (TwoLowCore u)).filter (fun x => x.1 = i)).card = u := by
    have e : (Finset.univ : Finset (TwoLowCore u)).filter (fun x => x.1 = i) =
        ({i} : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin u)) := by
      ext z
      rcases z with ⟨a,b⟩
      simp [eq_comm]
    rw [e,Finset.card_product,Finset.card_singleton,Finset.card_univ,Fintype.card_fin,one_mul]
  have h := quotient_count (A := twoLowCoreArc (u := u)) (R := cyclicFiveArc)
    Prod.fst (by intro x y; rfl) fibres
  rw [h,tournament_arcs cyclicFiveArc_tournament,Fintype.card_fin]
  rw [(by decide : Nat.choose 5 2 = 10),pow_two]

private noncomputable def twoLowOrderIso (u n : ℕ) (hn : 5*u ≤ n) :
    (TwoLowCore u ⊕ Fin (n-5*u)) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod]; omega)

theorem weighted_two_low_double_witness {u n : ℕ} (hu : 2 ≤ u) (hn : 5*u ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧
      WeightedTriangleLiteralSat B (twoLowWeight u) ∧ (arcs B).card = 10*u^2 := by
  classical
  let e := twoLowOrderIso u n hn
  obtain ⟨hO,hS⟩ := twoLow_host_sat (Fin (n-5*u)) hu
  exact ⟨relabel e _,relabel_oriented e hO,weighted_relabel_sat e hS,
    (relabel_count e).trans (twoLow_host_arcs u _)⟩

end OrientedBlowup



-- Replay after TwoLowWitness. Host-independent uniform partition counts.

namespace OrientedBlowup

/-- Count a partitioned host from its quotient, without any specified
model of the vertex type. The copy must cover the host, and independence
rules out the extra arcs within its parts. -/
theorem WeightedCopy.uniform_arcs_of_univ {V I : Type*}
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}
    (C : WeightedCopy A Q (fun _ => u)) (hC : C.carrier = Finset.univ)
    (hQ : ∀ i, ¬ Q i i)
    (indep : ∀ i, ∀ x ∈ C.part i, ∀ y ∈ C.part i, ¬ A x y) :
    (arcs A).card = (arcs Q).card * (u*u) := by
  classical
  have cov (x : V) : ∃ i, x ∈ C.part i :=
    C.mem_carrier.mp (hC.symm ▸ (Finset.mem_univ _))
  let p (x : V) : I := Classical.choose (cov x)
  have hp (x : V) : x ∈ C.part (p x) := Classical.choose_spec (cov x)
  have fs (i : I) : (Finset.univ.filter (fun x => p x = i)).card = u := by
    have e : Finset.univ.filter (fun x => p x = i) = C.part i := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => h ▸ hp x,fun h => C.unique_part (hp x) h⟩
    rw [e,C.size]
  have arc (x y : V) : A x y ↔ Q (p x) (p y) := by
    by_cases h : p x = p y
    · have hA : ¬ A x y := indep (p x) x (hp x) y (h.symm ▸ hp y)
      have hR : ¬ Q (p x) (p y) := h ▸ hQ (p x)
      exact iff_of_false hA hR
    · exact C.cross _ _ h _ (hp x) _ (hp y)
  exact quotient_count p arc fs

/-- The order-independent (10u^2) arc count for the forced R5 core. -/
theorem twoLow_arcs_of_univ {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → Prop} {u : ℕ}
    (C : WeightedCopy A cyclicFiveArc (fun _ => u)) (hC : C.carrier = Finset.univ)
    (indep : ∀ i, ∀ x ∈ C.part i, ∀ y ∈ C.part i, ¬ A x y) :
    (arcs A).card = 10*u^2 := by
  rw [C.uniform_arcs_of_univ hC cyclicFiveArc_tournament.1.1 indep,
    tournament_arcs cyclicFiveArc_tournament,Fintype.card_fin,
    (by decide : Nat.choose 5 2 = 10),pow_two]

end OrientedBlowup

