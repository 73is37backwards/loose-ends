module

public import problems.prime_tournament_blowup_saturation.lean.main
public import Mathlib.Logic.Relation

/-! Copies with prescribed unequal class sizes. Internal host arcs remain unrestricted. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*}

structure WeightedCopy (A : V → V → Prop) (Q : I → I → Prop) (w : I → ℕ) where
  part : I → Finset V
  size : ∀ i, (part i).card = w i
  disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  cross : ∀ i j, i ≠ j → ∀ x ∈ part i, ∀ y ∈ part j, (A x y ↔ Q i j)

variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

namespace WeightedCopy

variable [DecidableEq V] [Fintype I]

def carrier (C : WeightedCopy A Q w) : Finset V := Finset.univ.biUnion C.part

theorem mem_carrier (C : WeightedCopy A Q w) {x : V} :
    x ∈ C.carrier ↔ ∃ i, x ∈ C.part i := by
  simp [carrier]

theorem part_subset (C : WeightedCopy A Q w) (i : I) : C.part i ⊆ C.carrier :=
  fun _ h => C.mem_carrier.mpr ⟨i, h⟩

theorem carrier_size (C : WeightedCopy A Q w) : C.carrier.card = ∑ i, w i := by
  unfold carrier
  rw [Finset.card_biUnion]
  · simp [C.size]
  · intro i _ j _ h
    exact C.disjoint i j h

omit [DecidableEq V] [Fintype I] in
theorem unique_part (C : WeightedCopy A Q w) {i j : I} {x : V}
    (hi : x ∈ C.part i) (hj : x ∈ C.part j) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (C.disjoint i j hn) hi hj

def OutsideIndependent (C : WeightedCopy A Q w) : Prop :=
  ∀ x, x ∉ C.carrier → ∀ y, y ∉ C.carrier → ¬ Adj A x y

theorem difference_card_eq (C D : WeightedCopy A Q w) :
    (C.carrier \ D.carrier).card = (D.carrier \ C.carrier).card := by
  have hc := Finset.card_sdiff_add_card_inter C.carrier D.carrier
  have hd := Finset.card_sdiff_add_card_inter D.carrier C.carrier
  rw [carrier_size] at hc hd
  rw [Finset.inter_comm] at hd
  omega

theorem kept_other_parts (C D : WeightedCopy A Q w) (hD : D.OutsideIndependent)
    (hQ : Complete Q) {i j : I} (ne : i ≠ j) {x : V}
    (hx : x ∈ C.part i) (hn : x ∉ D.carrier) : C.part j ⊆ D.carrier := by
  intro y hy
  by_contra kn
  apply hD x hn y kn
  rcases hQ i j ne with h | h
  · exact Or.inl ((C.cross i j ne x hx y hy).mpr h)
  · exact Or.inr ((C.cross j i ne.symm y hy x hx).mpr h)

theorem difference_one_part [Nonempty I] (C D : WeightedCopy A Q w)
    (hD : D.OutsideIndependent) (hQ : Complete Q) :
    ∃ i, C.carrier \ D.carrier ⊆ C.part i := by
  classical
  by_cases hn : (C.carrier \ D.carrier).Nonempty
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨hc, hd⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i, hi⟩ := C.mem_carrier.mp hc
    refine ⟨i, ?_⟩
    intro y hy
    obtain ⟨hc', hd'⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨j, hj⟩ := C.mem_carrier.mp hc'
    by_cases e : i = j
    · exact e.symm ▸ hj
    · exact (hd' (C.kept_other_parts D hD hQ e hi hd hj)).elim
  · exact ⟨Classical.ofNonempty, fun x hx => (hn ⟨x, hx⟩).elim⟩

theorem differences_one_part [Nonempty I] (C D : WeightedCopy A Q w)
    (hC : C.OutsideIndependent) (hD : D.OutsideIndependent) (hQ : Complete Q) :
    ∃ i j, (C.carrier \ D.carrier ⊆ C.part i) ∧
      (D.carrier \ C.carrier ⊆ D.part j) ∧
      (C.carrier \ D.carrier).card = (D.carrier \ C.carrier).card := by
  obtain ⟨i, hi⟩ := C.difference_one_part D hD hQ
  obtain ⟨j, hj⟩ := D.difference_one_part C hC hQ
  exact ⟨i, j, hi, hj, C.difference_card_eq D⟩

def Survives (C : WeightedCopy A Q w) (S : Finset V) (i : I) : Prop :=
  ∃ x ∈ S, x ∈ C.part i

theorem survives_of_diff_one_part (C D : WeightedCopy A Q w)
    (hw : ∀ i, 0 < w i) {i j : I} (h : C.carrier \ D.carrier ⊆ C.part i)
    (hne : j ≠ i) : C.Survives (C.carrier ∩ D.carrier) j := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j : 0 < (C.part j).card)
  have hc := C.part_subset j hx
  have hd : x ∈ D.carrier := by
    by_contra hn
    exact hne (C.unique_part hx (h (Finset.mem_sdiff.mpr ⟨hc, hn⟩)))
  exact ⟨x, Finset.mem_inter.mpr ⟨hc, hd⟩, hx⟩

end WeightedCopy

def WeightedStrongOn (A : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x y : ↥S, Relation.ReflTransGen (fun u v : ↥S => A u.1 v.1) x y

def triangleArc (i j : Fin 3) : Prop := (i.val + 1) % 3 = j.val

instance : DecidableRel triangleArc := by
  intro i j
  unfold triangleArc
  infer_instance

theorem triangleArc_irrefl : ∀ i, ¬ triangleArc i i := by decide +kernel

theorem triangleArc_asymm : ∀ i j, triangleArc i j → ¬ triangleArc j i := by decide +kernel

theorem triangleArc_complete : Complete triangleArc := by
  intro i j h
  exact (by decide +kernel : ∀ a b, a ≠ b → triangleArc a b ∨ triangleArc b a) i j h

theorem triangleArc_tournament : Tournament triangleArc :=
  ⟨⟨triangleArc_irrefl, triangleArc_asymm⟩, triangleArc_complete⟩

theorem triangleArc_route : ∀ i j, triangleArc i j ∨
    (∃ k, triangleArc i k ∧ triangleArc k j) ∨
    (∃ k l, triangleArc i k ∧ triangleArc k l ∧ triangleArc l j) := by decide +kernel

theorem triangleArc_remaining : ∀ i : Fin 3, ∃ p q : Fin 3,
    p ≠ i ∧ q ≠ i ∧ triangleArc p q ∧ ∀ j, j ≠ i → j = p ∨ j = q := by decide +kernel

namespace WeightedCopy

variable [DecidableEq V] {w3 : Fin 3 → ℕ}

omit [DecidableEq V] in
theorem arc_of_triangle_parts (C : WeightedCopy A triangleArc w3)
    {i j : Fin 3} {x y : V} (hx : x ∈ C.part i) (hy : y ∈ C.part j)
    (q : triangleArc i j) : A x y :=
  (C.cross i j (fun e => triangleArc_irrefl i (e.symm ▸ q)) x hx y hy).mpr q

theorem strong_of_survives_all (C : WeightedCopy A triangleArc w3)
    {S : Finset V} (hS : S ⊆ C.carrier) (hs : ∀ i, C.Survives S i) :
    WeightedStrongOn A S := by
  intro x y
  obtain ⟨i, hx⟩ := C.mem_carrier.mp (hS x.2)
  obtain ⟨j, hy⟩ := C.mem_carrier.mp (hS y.2)
  rcases triangleArc_route i j with h | ⟨k, hk, hkj⟩ | ⟨k, l, hk, hkl, hlj⟩
  · exact .single (C.arc_of_triangle_parts hx hy h)
  · obtain ⟨z, hzS, hz⟩ := hs k
    let a : ↥S := ⟨z, hzS⟩
    have e₁ : A x.1 a.1 := C.arc_of_triangle_parts hx hz hk
    have e₂ : A a.1 y.1 := C.arc_of_triangle_parts hz hy hkj
    exact (Relation.ReflTransGen.single (r := fun u v : ↥S => A u.1 v.1)
      (a := x) (b := a) e₁).tail e₂
  · obtain ⟨z, hzS, hz⟩ := hs k
    obtain ⟨v, hvS, hv⟩ := hs l
    let a : ↥S := ⟨z, hzS⟩
    let b : ↥S := ⟨v, hvS⟩
    have e₁ : A x.1 a.1 := C.arc_of_triangle_parts hx hz hk
    have e₂ : A a.1 b.1 := C.arc_of_triangle_parts hz hv hkl
    have e₃ : A b.1 y.1 := C.arc_of_triangle_parts hv hy hlj
    exact ((Relation.ReflTransGen.single (r := fun u v : ↥S => A u.1 v.1)
      (a := x) (b := a) e₁).tail e₂).tail e₃

omit [DecidableEq V] in
theorem path_stays_in_terminal_part (C : WeightedCopy A triangleArc w3)
    {S : Finset V} {p q : Fin 3} (hpq : triangleArc p q)
    (cover : ∀ x ∈ S, x ∈ C.part p ∨ x ∈ C.part q)
    {x y : ↥S} (h : Relation.ReflTransGen (fun u v : ↥S => A u.1 v.1) x y)
    (hx : x.1 ∈ C.part q) : y.1 ∈ C.part q := by
  induction h with
  | refl => exact hx
  | @tail z v _ ed ih =>
    rcases cover v.1 v.2 with hv | hv
    · have hne : q ≠ p := fun e => triangleArc_irrefl p (e ▸ hpq)
      exact (triangleArc_asymm p q hpq ((C.cross q p hne z.1 ih v.1 hv).mp ed)).elim
    · exact hv

/-- With at least two surviving classes, host arcs internal to a class do not
alter the equivalence between strong connectivity and all three surviving. -/
theorem strong_iff_survives_all (C : WeightedCopy A triangleArc w3)
    {S : Finset V} (hS : S ⊆ C.carrier)
    (wide : ∀ i, ¬ C.Survives S i → ∀ j, j ≠ i → C.Survives S j) :
    WeightedStrongOn A S ↔ ∀ i, C.Survives S i := by
  classical
  refine ⟨?_, C.strong_of_survives_all hS⟩
  intro strong i
  by_contra hn
  obtain ⟨p, q, pi, qi, e, last⟩ := triangleArc_remaining i
  have cover (x : V) (hx : x ∈ S) : x ∈ C.part p ∨ x ∈ C.part q := by
    obtain ⟨j, hj⟩ := C.mem_carrier.mp (hS hx)
    have hne : j ≠ i := fun e => hn ⟨x, hx, e ▸ hj⟩
    rcases last j hne with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj
  obtain ⟨x, hxS, hx⟩ := wide i hn p pi
  obtain ⟨y, hyS, hy⟩ := wide i hn q qi
  have endq := C.path_stays_in_terminal_part e cover
    (strong ⟨y, hyS⟩ ⟨x, hxS⟩) hy
  have eq := C.unique_part hx endq
  exact triangleArc_irrefl p (eq.symm ▸ e)

theorem overlap_strong_iff_survives_all (C D : WeightedCopy A triangleArc w3)
    (hD : D.OutsideIndependent) (hw : ∀ i, 0 < w3 i) :
    WeightedStrongOn A (C.carrier ∩ D.carrier) ↔
      ∀ i, C.Survives (C.carrier ∩ D.carrier) i := by
  refine C.strong_iff_survives_all Finset.inter_subset_left ?_
  obtain ⟨i, hi⟩ := C.difference_one_part D hD triangleArc_complete
  intro j hj k hk
  have eq : j = i := by
    by_contra hn
    exact hj (C.survives_of_diff_one_part D hw hi hn)
  exact C.survives_of_diff_one_part D hw hi (eq ▸ hk)

theorem overlap_survives_all_agrees (C D : WeightedCopy A triangleArc w3)
    (hC : C.OutsideIndependent) (hD : D.OutsideIndependent) (hw : ∀ i, 0 < w3 i) :
    (∀ i, C.Survives (C.carrier ∩ D.carrier) i) ↔
      ∀ i, D.Survives (C.carrier ∩ D.carrier) i := by
  rw [← C.overlap_strong_iff_survives_all D hD hw]
  simpa only [Finset.inter_comm] using D.overlap_strong_iff_survives_all C hC hw

end WeightedCopy

end OrientedBlowup

