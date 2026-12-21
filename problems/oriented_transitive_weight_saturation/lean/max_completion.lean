module

public import problems.oriented_double_weight_saturation.lean.core

/-! A maximum-weight class in an active weighted core cannot have
an extra eligible vertex while at least two active vertices are omitted. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

namespace WeightedCopy

def fixedWithout (C : WeightedCopy A Q w) (i : I) : Finset V :=
  C.carrier \ C.part i

def EligibleFor (C : WeightedCopy A Q w) (i : I) (x : V) : Prop :=
  x ∉ C.fixedWithout i ∧
  ∀ j, j ≠ i → ∀ y ∈ C.part j, (A x y ↔ Q i j) ∧ (A y x ↔ Q j i)

noncomputable def eligiblePool (C : WeightedCopy A Q w) (i : I) : Finset V := by
  classical
  exact Finset.univ.filter (C.EligibleFor i)

omit [Fintype V] [DecidableEq I] in
theorem mem_fixedWithout (C : WeightedCopy A Q w) {i : I} {x : V} :
    x ∈ C.fixedWithout i ↔ ∃ j, j ≠ i ∧ x ∈ C.part j := by
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := C.mem_carrier.mp (Finset.mem_sdiff.mp hx).1
    exact ⟨j,fun e => (Finset.mem_sdiff.mp hx).2 (e ▸ hj),hj⟩
  · rintro ⟨j,ne,hj⟩
    exact Finset.mem_sdiff.mpr ⟨C.part_subset j hj,fun hi => ne (C.unique_part hj hi)⟩

omit [DecidableEq I] in
theorem mem_eligiblePool (C : WeightedCopy A Q w) (i : I) (x : V) :
    x ∈ C.eligiblePool i ↔ C.EligibleFor i x := by
  classical
  simp [eligiblePool]

omit [DecidableEq I] in
theorem part_subset_eligiblePool (C : WeightedCopy A Q w) (i : I) :
    C.part i ⊆ C.eligiblePool i := by
  intro x hx
  refine (C.mem_eligiblePool i x).mpr ⟨fun h => (Finset.mem_sdiff.mp h).2 hx,?_⟩
  intro j ne y hy
  exact ⟨C.cross i j ne.symm x hx y hy,C.cross j i ne y hy x hx⟩

/-- Replace only the named class; the rest of the copy stays fixed. -/
def completePart (C : WeightedCopy A Q w) (i : I) (S : Finset V)
    (eligible : S ⊆ C.eligiblePool i) (sz : S.card = w i) : WeightedCopy A Q w where
  part j := if j = i then S else C.part j
  size j := by
    by_cases h : j=i
    · subst j
      simp [sz]
    · simp [h,C.size]
  disjoint j k ne := by
    by_cases ej : j=i
    · subst j
      rw [ite_eq_left rfl,ite_eq_right ne.symm,Finset.disjoint_left]
      exact fun x hx hy => ((C.mem_eligiblePool i x).mp (eligible hx)).1
        (C.mem_fixedWithout.mpr ⟨k,ne.symm,hy⟩)
    · by_cases ek : k=i
      · subst k
        rw [ite_eq_right ej,ite_eq_left rfl,Finset.disjoint_left]
        exact fun x hx hy => ((C.mem_eligiblePool i x).mp (eligible hy)).1
          (C.mem_fixedWithout.mpr ⟨j,ej,hx⟩)
      · rw [ite_eq_right ej,ite_eq_right ek]
        exact C.disjoint j k ne
  cross j k ne x hx y hy := by
    by_cases ej : j=i
    · subst j
      rw [ite_eq_left rfl] at hx
      rw [ite_eq_right ne.symm] at hy
      exact (((C.mem_eligiblePool i x).mp (eligible hx)).2 k ne.symm y hy).1
    · by_cases ek : k=i
      · subst k
        rw [ite_eq_right ej] at hx
        rw [ite_eq_left rfl] at hy
        exact (((C.mem_eligiblePool i y).mp (eligible hy)).2 j ej x hx).2
      · rw [ite_eq_right ej] at hx
        rw [ite_eq_right ek] at hy
        exact C.cross j k ne x hx y hy

theorem completePart_carrier (C : WeightedCopy A Q w) (i : I) (S : Finset V)
    (eligible : S ⊆ C.eligiblePool i) (sz : S.card = w i) :
    (C.completePart i S eligible sz).carrier = C.fixedWithout i ∪ S := by
  classical
  ext x
  rw [mem_carrier,Finset.mem_union,mem_fixedWithout]
  constructor
  · rintro ⟨j,hj⟩
    by_cases e : j=i
    · right
      simpa [completePart,e] using hj
    · exact Or.inl ⟨j,e,by simpa [completePart,e] using hj⟩
  · rintro (⟨j,ne,hj⟩|hs)
    · exact ⟨j,by simpa [completePart,ne] using hj⟩
    · exact ⟨i,by simpa [completePart] using hs⟩

private theorem completion_forbids_outside_arc (C : WeightedCopy A Q w)
    (rules : GeneralWeightedCoreRules A Q w) (i : I) {a b : V}
    (af : a ∉ C.fixedWithout i) (bf : b ∉ C.fixedWithout i)
    (room : w i ≤ ((C.eligiblePool i).erase a |>.erase b).card) : ¬ Adj A a b := by
  classical
  obtain ⟨S,hsub,hcard⟩ := Finset.exists_subset_card_eq room
  have elig : S ⊆ C.eligiblePool i := fun x hx =>
    (Finset.mem_erase.mp ((Finset.mem_erase.mp (hsub hx)).2)).2
  let D := C.completePart i S elig hcard
  have car := C.completePart_carrier i S elig hcard
  have an : a ∉ D.carrier := by
    rw [car,Finset.mem_union]
    rintro (h|h)
    · exact af h
    · exact (Finset.mem_erase.mp ((Finset.mem_erase.mp (hsub h)).2)).1 rfl
  have bn : b ∉ D.carrier := by
    rw [car,Finset.mem_union]
    rintro (h|h)
    · exact bf h
    · exact (Finset.mem_erase.mp (hsub h)).1 rfl
  exact rules.outside D a an b bn

omit [Fintype V] [DecidableEq I] in
private theorem no_all_neighbors_fixed (C : WeightedCopy A Q w)
    (rules : GeneralWeightedCoreRules A Q w) (hQ : Complete Q) (i : I)
    (maxi : ∀ j, w j ≤ w i) (v : V)
    (hfix : ∀ y, Adj A v y → y ∈ C.fixedWithout i) : False := by
  classical
  obtain ⟨b,hb⟩ := rules.active v
  obtain ⟨D,hbD⟩ := rules.avoid b
  have hvD : v ∈ D.carrier := by
    by_contra hv
    exact rules.outside D v hv b hbD hb
  obtain ⟨j,hj⟩ := D.mem_carrier.mp hvD
  have sub : D.carrier \ D.part j ⊆ (C.fixedWithout i).erase b := by
    intro x hx
    obtain ⟨hxD,hxj⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨k,hk⟩ := D.mem_carrier.mp hxD
    have ne : j ≠ k := fun h => hxj (h.symm ▸ hk)
    have hAdj : Adj A v x := by
      rcases hQ j k ne with e|e
      · exact Or.inl ((D.cross j k ne v hj x hk).mpr e)
      · exact Or.inr ((D.cross k j ne.symm x hk v hj).mpr e)
    exact Finset.mem_erase.mpr ⟨fun e => hbD (e ▸ hxD),hfix x hAdj⟩
  have lc := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (D.part_subset j),D.carrier_size,D.size,
    Finset.card_erase_of_mem (hfix b hb),fixedWithout,
    Finset.card_sdiff_of_subset (C.part_subset i),C.carrier_size,C.size] at lc
  have ge := maxi j
  have ge₂ := Finset.card_le_card (D.part_subset j)
  rw [D.size,D.carrier_size] at ge₂
  have hpos : 0 < (C.fixedWithout i).card := Finset.card_pos.mpr ⟨b,hfix b hb⟩
  rw [fixedWithout,Finset.card_sdiff_of_subset (C.part_subset i),C.carrier_size,C.size] at hpos
  omega

/-- Given two or more active omissions, no maximum-weight class has an
eligible vertex outside its current part. No internal independence is assumed. -/
theorem max_completion_rigid (C : WeightedCopy A Q w)
    (rules : GeneralWeightedCoreRules A Q w) (hQ : Complete Q) (i : I)
    (maxi : ∀ j, w j ≤ w i) (large : (∑ j, w j)+2 ≤ Fintype.card V) :
    C.eligiblePool i = C.part i := by
  classical
  let N := C.eligiblePool i
  have lo : w i ≤ N.card := by
    have h := Finset.card_le_card (C.part_subset_eligiblePool i)
    simpa [C.size,N] using h
  have erase_one (F : Finset V) (x : V) : F.card ≤ (F.erase x).card+1 := by
    by_cases hx : x ∈ F
    · rw [Finset.card_erase_of_mem hx]
      omega
    · simp [Finset.erase_eq_of_notMem hx]
  have no_big : N.card < w i+2 := by
    by_contra hn
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
    have xF := ((C.mem_eligiblePool i x).mp hx).1
    apply C.no_all_neighbors_fixed rules hQ i maxi x
    intro y adj
    by_contra yF
    have lc := erase_one N x
    have lc' := erase_one (N.erase x) y
    exact C.completion_forbids_outside_arc rules i xF yF
      (by change w i ≤ ((N.erase x).erase y).card; omega) adj
  have hiSum : w i ≤ ∑ j, w j := by
    have h := Finset.card_le_card (C.part_subset i)
    rwa [C.size,C.carrier_size] at h
  have no_next : N.card ≠ w i+1 := by
    intro hn
    have cover : (Finset.univ : Finset V) ⊆ C.fixedWithout i ∪ N := by
      intro x _
      by_contra hx
      have nF : x ∉ C.fixedWithout i := fun h => hx (Finset.mem_union.mpr (Or.inl h))
      have nN : x ∉ N := fun h => hx (Finset.mem_union.mpr (Or.inr h))
      apply C.no_all_neighbors_fixed rules hQ i maxi x
      intro y adj
      by_contra yF
      have lc := erase_one N y
      exact C.completion_forbids_outside_arc rules i nF yF
        (by change w i ≤ ((N.erase x).erase y).card
            rw [Finset.erase_eq_of_notMem nN]
            omega) adj
    have ub := (Finset.card_le_card cover).trans
      (Finset.card_union_le (C.fixedWithout i) N)
    rw [Finset.card_univ,fixedWithout,Finset.card_sdiff_of_subset (C.part_subset i),
      C.carrier_size,C.size,hn] at ub
    omega
  symm
  apply Finset.eq_of_subset_of_card_le (C.part_subset_eligiblePool i)
  rw [C.size]
  change N.card ≤ w i
  omega


/-- The extension form of rigidity, useful when one additional eligible
vertex is produced by a different copy. -/
theorem mem_part_of_max_eligible (C : WeightedCopy A Q w)
    (rules : GeneralWeightedCoreRules A Q w) (hQ : Complete Q) (i : I)
    (maxi : ∀ j, w j ≤ w i) (large : (∑ j, w j)+2 ≤ Fintype.card V)
    {x : V} (hx : C.EligibleFor i x) : x ∈ C.part i := by
  rw [← C.max_completion_rigid rules hQ i maxi large]
  exact (C.mem_eligiblePool i x).mpr hx

/-- Two copies agreeing on every other class have the same maximum class. -/
theorem max_part_eq_of_other_parts_eq (C D : WeightedCopy A Q w)
    (rules : GeneralWeightedCoreRules A Q w) (hQ : Complete Q) (i : I)
    (maxi : ∀ j, w j ≤ w i) (large : (∑ j, w j)+2 ≤ Fintype.card V)
    (agree : ∀ j, j ≠ i → C.part j = D.part j) : C.part i = D.part i := by
  symm
  apply Finset.eq_of_subset_of_card_le ?_ (by rw [C.size,D.size])
  intro x hx
  apply C.mem_part_of_max_eligible rules hQ i maxi large
  constructor
  · intro xf
    obtain ⟨j,ne,hj⟩ := C.mem_fixedWithout.mp xf
    exact ne (D.unique_part (agree j ne ▸ hj) hx)
  · intro j ne y hy
    have hyD : y ∈ D.part j := agree j ne ▸ hy
    exact ⟨D.cross _ _ ne.symm _ hx _ hyD,D.cross _ _ ne _ hyD _ hx⟩

end WeightedCopy
end OrientedBlowup

#print axioms OrientedBlowup.WeightedCopy.completePart_carrier
#print axioms OrientedBlowup.WeightedCopy.max_completion_rigid

#print axioms OrientedBlowup.WeightedCopy.max_part_eq_of_other_parts_eq
