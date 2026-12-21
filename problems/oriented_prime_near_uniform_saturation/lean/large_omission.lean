module

public import problems.oriented_double_weight_saturation.lean.core

@[expose] public section

open scoped BigOperators

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ} {u M t : ℕ}

abbrev GapComponents (A : V → V → Prop) := (missingGraph A).ConnectedComponent

structure GapWeightCard (A : V → V → Prop) (Q : I → I → Prop) (w : I → ℕ)
    (E : GapComponents A) where
  copy : WeightedCopy A Q w
  deleted : copy.carrierᶜ ⊆ weightedMissingBlock E
  equiv : {B : GapComponents A // B ≠ E} ≃ I
  contained : ∀ B, weightedMissingBlock B.val ⊆ copy.part (equiv B)

theorem gap_weight_card_of_component (hQ : Complete Q)
    (rules : GeneralWeightedCoreRules A Q w)
    (lo : ∀ i, u ≤ w i) (hi : ∀ i, w i ≤ M)
    (gap : M < 2*u) (tu : u ≤ t)
    (hsize : Fintype.card V = (∑ i, w i)+t)
    (large : ∀ B : GapComponents A, t ≤ (weightedMissingBlock B).card)
    (small : ∀ B : GapComponents A, (weightedMissingBlock B).card ≤ M)
    (E : GapComponents A) : Nonempty (GapWeightCard A Q w E) := by
  classical
  obtain ⟨x,hx⟩ := weightedMissingBlock_nonempty E
  have hxE := (weightedMissingBlock_mem E x).mp hx
  obtain ⟨C,hxC⟩ := rules.avoid x
  have del : C.carrierᶜ ⊆ weightedMissingBlock E := by
    intro y hy
    exact (weightedMissingBlock_mem E y).mpr
      ((general_weighted_omit_same_component rules C (Finset.mem_compl.mp hy) hxC).trans hxE)
  have ex (B : {B : GapComponents A // B ≠ E}) :
      ∃ i, weightedMissingBlock B.val ⊆ C.part i :=
    general_weighted_block_in_part C hQ B.val
      (general_weighted_unaffected_block rules C hxC B.val (fun e => B.2 (e.trans hxE)))
  let f (B : {B : GapComponents A // B ≠ E}) : I := Classical.choose (ex B)
  have parts (B : {B : GapComponents A // B ≠ E}) :
      weightedMissingBlock B.val ⊆ C.part (f B) := Classical.choose_spec (ex B)
  have ij : Function.Injective f := by
    intro B D eq
    by_contra hn
    have ne : B.val ≠ D.val := fun h => hn (Subtype.ext h)
    have sub : weightedMissingBlock B.val ∪ weightedMissingBlock D.val ⊆ C.part (f B) :=
      Finset.union_subset (parts B) (eq.symm ▸ parts D)
    have sz := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint (weightedMissingBlock_disjoint ne),C.size] at sz
    have ha := large B.val
    have hb := large D.val
    have hj := hi (f B)
    omega
  have compl : C.carrierᶜ.card = t := by rw [Finset.card_compl,C.carrier_size,hsize]; omega
  have residual : (weightedMissingBlock E \ C.carrierᶜ).card < u := by
    rw [Finset.card_sdiff_of_subset del,compl]
    have s := small E
    omega
  have onto : Function.Surjective f := by
    intro l
    by_contra hn
    have sub : C.part l ⊆ weightedMissingBlock E \ C.carrierᶜ := by
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨?_,fun h => Finset.mem_compl.mp h (C.part_subset l hy)⟩
      by_contra hE
      let J : {B : GapComponents A // B ≠ E} :=
        ⟨(missingGraph A).connectedComponentMk y,fun h => hE ((weightedMissingBlock_mem E y).mpr h)⟩
      have hyJ : y ∈ weightedMissingBlock J.val := (weightedMissingBlock_mem _ _).mpr rfl
      exact hn ⟨J,C.unique_part (parts J hyJ) hy⟩
    have c := Finset.card_le_card sub
    rw [C.size] at c
    have l := lo l
    omega
  exact ⟨⟨C,del,Equiv.ofBijective f ⟨ij,onto⟩,parts⟩⟩

end OrientedBlowup

namespace OrientedBlowup

theorem gap_prime_of_all_deleted {J : Type*} [Fintype J] {R : J → J → Prop}
    (four : 4 ≤ Fintype.card J)
    (cards : ∀ E : J, IsPrime (fun x y : {B : J // B ≠ E} => R x.val y.val)) :
    IsPrime R := by
  classical
  intro S hs
  by_contra h
  push Not at h
  obtain ⟨a,ha,b,hb,ab⟩ := h.1
  obtain ⟨c,hc⟩ : ∃ c, c ∉ S := by
    by_contra! hAll
    exact h.2 (Set.eq_univ_of_forall hAll)
  have spare : ∃ d : J, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    by_contra! hAll
    have eq : ({a,b,c} : Finset J) = Finset.univ := by
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_univ,iff_true]
      by_cases za : z = a
      · exact Or.inl za
      by_cases zb : z = b
      · exact Or.inr (Or.inl zb)
      exact Or.inr (Or.inr (hAll z za zb))
    have c1 := Finset.card_insert_le a ({b,c} : Finset J)
    have c2 := Finset.card_le_two (a := b) (b := c)
    have cr := congrArg Finset.card eq
    rw [Finset.card_univ] at cr
    omega
  obtain ⟨d,da,db,dc⟩ := spare
  let S' : Set {B : J // B ≠ d} := {z | z.val ∈ S}
  have mod : IsModule (fun x y : {B : J // B ≠ d} => R x.val y.val) S' :=
    fun z hz x hx y hy => hs z.val hz x.val hx y.val hy
  rcases cards d S' mod with small|all
  · have eq := small (show (⟨a,Ne.symm da⟩ : {B : J // B ≠ d}) ∈ S' from ha)
      (show (⟨b,Ne.symm db⟩ : {B : J // B ≠ d}) ∈ S' from hb)
    exact ab (congrArg Subtype.val eq)
  · have e : (⟨c,Ne.symm dc⟩ : {B : J // B ≠ d}) ∈ S' := by rw [all]; trivial
    exact hc e

end OrientedBlowup

#print axioms OrientedBlowup.gap_weight_card_of_component
#print axioms OrientedBlowup.gap_prime_of_all_deleted

namespace OrientedBlowup

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ} {u M t : ℕ}

noncomputable def gapQuotient (A : V → V → Prop) (B D : GapComponents A) : Prop :=
  A (weightedBlockRep B) (weightedBlockRep D)

omit [DecidableEq V] in
theorem gap_quotient_tournament (hA : Oriented A) : Tournament (gapQuotient A) := by
  refine ⟨⟨fun x => hA.1 _,fun x y => hA.2 _ _⟩,?_⟩
  intro B D hn
  have b := (weightedMissingBlock_mem B _).mp (weightedBlockRep_mem B)
  have d := (weightedMissingBlock_mem D _).mp (weightedBlockRep_mem D)
  change Adj A (weightedBlockRep B) (weightedBlockRep D)
  exact weighted_distinct_blocks_adj (fun e => hn (b.symm.trans (e.trans d)))

omit [DecidableEq I] in
theorem GapWeightCard.cross {E : GapComponents A} (C : GapWeightCard A Q w E)
    {B D : {B : GapComponents A // B ≠ E}} (ne : B ≠ D) {x y : V}
    (hx : x ∈ weightedMissingBlock B.val) (hy : y ∈ weightedMissingBlock D.val) :
    A x y ↔ Q (C.equiv B) (C.equiv D) :=
  C.copy.cross _ _ (fun h => ne (C.equiv.injective h)) _ (C.contained B hx) _ (C.contained D hy)

omit [DecidableEq I] in
theorem GapWeightCard.quotient_cross {E : GapComponents A} (C : GapWeightCard A Q w E)
    (B D : {B : GapComponents A // B ≠ E}) (ne : B ≠ D) :
    gapQuotient A B.val D.val ↔ Q (C.equiv B) (C.equiv D) :=
  C.cross ne (weightedBlockRep_mem B.val) (weightedBlockRep_mem D.val)

omit [DecidableEq I] in
theorem GapWeightCard.quotient_prime {E : GapComponents A} (C : GapWeightCard A Q w E)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) :
    IsPrime (fun x y : {B : GapComponents A // B ≠ E} => gapQuotient A x.val y.val) := by
  classical
  let P : Partition (fun x y : {B : GapComponents A // B ≠ E} =>
      gapQuotient A x.val y.val) Q :=
    ⟨C.equiv,C.equiv.surjective,fun a b ne => C.quotient_cross a b (fun e => ne (congrArg (fun x => C.equiv x) e))⟩
  intro L hL
  by_cases eq : L = Set.univ
  · exact Or.inr eq
  · left
    obtain ⟨x,hx⟩ : ∃ x, x ∉ L := by
      by_contra! h
      exact eq (Set.eq_univ_of_forall h)
    have un := module_one_fibre P hp (prime_mixed hp hq) hL ⟨x,hx⟩
    intro a ha b hb
    exact C.equiv.injective (un ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩)

omit [DecidableEq I] in
theorem gap_component_count {E : GapComponents A} (C : GapWeightCard A Q w E) :
    Fintype.card (GapComponents A) = Fintype.card I+1 := by
  classical
  have e := Fintype.card_congr C.equiv
  rw [WeightedCopy.deleted_card_size] at e
  have h : 0 < Fintype.card (GapComponents A) := Fintype.card_pos_iff.mpr ⟨E⟩
  omega

omit [DecidableEq I] in
theorem gap_quotient_uniform
    (four : 4 ≤ Fintype.card (GapComponents A))
    (cards : ∀ E : GapComponents A, GapWeightCard A Q w E)
    {B D : GapComponents A} (ne : B ≠ D)
    {x y : V} (hx : x ∈ weightedMissingBlock B) (hy : y ∈ weightedMissingBlock D) :
    A x y ↔ gapQuotient A B D := by
  classical
  obtain ⟨E,eb,ed⟩ : ∃ E : GapComponents A, E ≠ B ∧ E ≠ D := by
    by_contra! hn
    have e : ({B,D} : Finset (GapComponents A)) = Finset.univ := by
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_univ,iff_true]
      by_cases h : z = B
      · exact Or.inl h
      · exact Or.inr (hn z h)
    have hd := Finset.card_le_two (a := B) (b := D)
    rw [e,Finset.card_univ] at hd
    omega
  let i : {B : GapComponents A // B ≠ E} := ⟨B,Ne.symm eb⟩
  let j : {B : GapComponents A // B ≠ E} := ⟨D,Ne.symm ed⟩
  have ij : i ≠ j := fun e => ne (congrArg Subtype.val e)
  exact ((cards E).cross ij hx hy).trans ((cards E).quotient_cross i j ij).symm

omit [DecidableEq I] in
theorem gap_component_deleted_full
    {E : GapComponents A} (C : GapWeightCard A Q w E)
    (four : 4 ≤ Fintype.card (GapComponents A))
    (cards : ∀ E : GapComponents A, GapWeightCard A Q w E)
    (hp : IsPrime (gapQuotient A)) :
    C.copy.carrierᶜ = weightedMissingBlock E := by
  classical
  apply Finset.Subset.antisymm C.deleted
  intro x hx
  by_contra hn
  have hc : x ∈ C.copy.carrier := by simpa using hn
  obtain ⟨i,hi⟩ := C.copy.mem_carrier.mp hc
  let Z := C.equiv.symm i
  have zE : Z.val ≠ E := Z.property
  obtain ⟨B,be,bz,diff⟩ := general_weighted_prime_separates_pair hp (by omega) (Ne.symm zE)
  let Y : {B : GapComponents A // B ≠ E} := ⟨B,be⟩
  let y := weightedBlockRep B
  let z := weightedBlockRep Z.val
  have hy : y ∈ C.copy.part (C.equiv Y) := C.contained Y (weightedBlockRep_mem B)
  have hz : z ∈ C.copy.part i := by
    rw [← C.equiv.apply_symm_apply i]
    exact C.contained Z (weightedBlockRep_mem Z.val)
  have iy : C.equiv Y ≠ i := fun e => bz (congrArg Subtype.val
    (C.equiv.injective (e.trans (C.equiv.apply_symm_apply i).symm)))
  have ix := C.copy.cross _ _ iy y hy x hi
  have iz := C.copy.cross _ _ iy y hy z hz
  have qx := gap_quotient_uniform four cards be (weightedBlockRep_mem B) hx
  have qz := gap_quotient_uniform four cards bz (weightedBlockRep_mem B) (weightedBlockRep_mem Z.val)
  exact diff (qx.symm.trans (ix.trans (iz.symm.trans qz)))

end OrientedBlowup

#print axioms OrientedBlowup.gap_quotient_uniform
#print axioms OrientedBlowup.gap_component_deleted_full

namespace OrientedBlowup

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ} {u M t : ℕ}

omit [DecidableEq I] in
theorem gap_weight_two_max_le_total (hq : 3 ≤ Fintype.card I) (lo : ∀ i, u ≤ w i)
    (gap : M < 2*u) {peak : I} (attained : w peak = M) :
    2*M ≤ ∑ i, w i := by
  classical
  let L := (Finset.univ : Finset I).erase peak
  have n : L.card = Fintype.card I-1 := by simp [L]
  have c : ∑ _i ∈ L, u = L.card * u := by simp
  have m : 2*u ≤ ∑ i ∈ L, w i := calc
    2*u ≤ L.card*u := Nat.mul_le_mul_right u (by omega)
    _ = ∑ _i ∈ L, u := c.symm
    _ ≤ ∑ i ∈ L, w i := Finset.sum_le_sum (fun i _ => lo i)
  have e := Finset.sum_erase_add (Finset.univ : Finset I) w (Finset.mem_univ peak)
  change (∑ i ∈ L, w i) + w peak = ∑ i, w i at e
  rw [attained] at e
  omega

omit [DecidableEq I] in
theorem gap_part_eq_intact_block {E : GapComponents A}
    (C : GapWeightCard A Q w E) (del : C.copy.carrierᶜ = weightedMissingBlock E) (i : I) :
    C.copy.part i = weightedMissingBlock (C.equiv.symm i).val := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    have hc := C.copy.part_subset i hx
    have n : (missingGraph A).connectedComponentMk x ≠ E := by
      intro c
      have ex : x ∈ weightedMissingBlock E := (weightedMissingBlock_mem _ _).mpr c
      exact Finset.mem_compl.mp (del.symm ▸ ex) hc
    let B : {B : GapComponents A // B ≠ E} := ⟨(missingGraph A).connectedComponentMk x,n⟩
    have xB : x ∈ weightedMissingBlock B.val := (weightedMissingBlock_mem _ _).mpr rfl
    have c := C.copy.unique_part (C.contained B xB) hx
    have cc : B = C.equiv.symm i := C.equiv.injective (c.trans (C.equiv.apply_symm_apply i).symm)
    exact cc ▸ xB
  · have h := C.contained (C.equiv.symm i)
    simpa only [C.equiv.apply_symm_apply] using h

/-- Large-omission rigidity for a narrow positive weight range. Input is
already restricted to the active host and assumes only the checked core rules.
If the maximum is attained, the total hypothesis follows from
`gap_weight_two_max_le_total`. -/
theorem gap_large_omission_equal_weights (hA : Oriented A) (hQ : Tournament Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (hu : 0 < u)
    (lo : ∀ i, u ≤ w i) (hi : ∀ i, w i ≤ M) (gap : M < 2*u) (tu : u ≤ t)
    (total : 2*M ≤ ∑ i, w i)
    (rules : GeneralWeightedCoreRules A Q w) (hsize : Fintype.card V = (∑ i, w i)+t) :
    (∀ i, w i = t) ∧ (∀ B : GapComponents A, (weightedMissingBlock B).card = t) ∧
    Fintype.card (GapComponents A) = Fintype.card I+1 ∧
    Tournament (gapQuotient A) ∧ IsPrime (gapQuotient A) ∧
    (∀ E : GapComponents A, ∃ e : {B : GapComponents A // B ≠ E} ≃ I,
      ∀ B D, B ≠ D → (gapQuotient A B.val D.val ↔ Q (e B) (e D))) ∧
    (∀ x y, A x y ↔ gapQuotient A ((missingGraph A).connectedComponentMk x)
      ((missingGraph A).connectedComponentMk y)) := by
  classical
  have larg (B : GapComponents A) : t ≤ (weightedMissingBlock B).card := by
    rw [weightedMissingBlock_card]
    exact general_weighted_component_lower rules hsize B
  have Mpos : 1 ≤ M := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    have h := (lo i).trans (hi i)
    omega
  have small (B : GapComponents A) : (weightedMissingBlock B).card ≤ M := by
    rw [weightedMissingBlock_card]
    exact general_weighted_missing_support_small rules hQ.2 hi hA.1 total Mpos (by omega) hsize B
  let cards (E : GapComponents A) : GapWeightCard A Q w E :=
    Classical.choice (gap_weight_card_of_component hQ.2 rules lo hi gap tu hsize larg small E)
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let E := (missingGraph A).connectedComponentMk v
  have card : Fintype.card (GapComponents A) = Fintype.card I+1 :=
    gap_component_count (cards E)
  have four : 4 ≤ Fintype.card (GapComponents A) := by omega
  have prime := gap_prime_of_all_deleted four (fun B => (cards B).quotient_prime hp hq)
  have del (B : GapComponents A) : (cards B).copy.carrierᶜ = weightedMissingBlock B :=
    gap_component_deleted_full (cards B) four cards prime
  have all (B : GapComponents A) : (weightedMissingBlock B).card = t := by
    rw [← del B,Finset.card_compl,(cards B).copy.carrier_size,hsize]
    omega
  have weights (i : I) : w i = t := by
    rw [← (cards E).copy.size i,gap_part_eq_intact_block (cards E) (del E),all]
  refine ⟨weights,all,card,gap_quotient_tournament hA,prime,
    fun B => ⟨(cards B).equiv,(cards B).quotient_cross⟩,?_⟩
  intro x y
  let X := (missingGraph A).connectedComponentMk x
  let Y := (missingGraph A).connectedComponentMk y
  have hx : x ∈ weightedMissingBlock X := (weightedMissingBlock_mem _ _).mpr rfl
  have hy : y ∈ weightedMissingBlock Y := (weightedMissingBlock_mem _ _).mpr rfl
  by_cases e : X = Y
  · have ey : y ∈ weightedMissingBlock X := e.symm ▸ hy
    have hna := general_weighted_independent_blocks rules hsize all hx ey
    change A x y ↔ gapQuotient A X Y
    rw [← e]
    exact ⟨fun h => (hna (Or.inl h)).elim,fun h => (hA.1 _ h).elim⟩
  · exact gap_quotient_uniform four cards e hx hy

end OrientedBlowup

#print axioms OrientedBlowup.gap_large_omission_equal_weights
