module

public import problems.oriented_transitive_weight_saturation.lean.dominant_families
public import problems.oriented_transitive_weight_saturation.lean.dominant_ranking_base

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {q : ℕ} {w : Fin q → ℕ}

def dominantRole (C : OrderedWeightedCopy A w) (h : Fin q) (x : V) : LargeRole :=
  if x ∈ orderedPrefix C h.val then .left
  else if x ∈ orderedPrefix C (h.val+1) then .big
  else if x ∈ C.carrier then .right
  else .omit

@[simp] theorem dominantRole_left (C : OrderedWeightedCopy A w) (h : Fin q) (x : V) :
    dominantRole C h x = .left ↔ x ∈ orderedPrefix C h.val := by
  by_cases a : x ∈ orderedPrefix C h.val <;>
    by_cases b : x ∈ orderedPrefix C (h.val+1) <;>
    by_cases c : x ∈ C.carrier <;>
    simp [dominantRole,a,b,c]

@[simp] theorem dominantRole_big (C : OrderedWeightedCopy A w) (h : Fin q) (x : V) :
    dominantRole C h x = .big ↔ x ∈ C.part h := by
  rw [orderedPart_iff]
  by_cases a : x ∈ orderedPrefix C h.val <;>
    by_cases b : x ∈ orderedPrefix C (h.val+1) <;>
    by_cases c : x ∈ C.carrier <;>
    simp [dominantRole,a,b,c]

@[simp] theorem dominantRole_right (C : OrderedWeightedCopy A w) (h : Fin q) (x : V) :
    dominantRole C h x = .right ↔ x ∈ C.carrier ∧ x ∉ orderedPrefix C (h.val+1) := by
  have ab : x ∈ orderedPrefix C h.val → x ∈ orderedPrefix C (h.val+1) :=
    fun hh => orderedPrefix_mono C (Nat.le_succ h.val) hh
  by_cases a : x ∈ orderedPrefix C h.val <;>
    by_cases b : x ∈ orderedPrefix C (h.val+1) <;>
    by_cases c : x ∈ C.carrier <;>
    simp [dominantRole,a,b,c] at ab ⊢

@[simp] theorem dominantRole_omit (C : OrderedWeightedCopy A w) (h : Fin q) (x : V) :
    dominantRole C h x = .omit ↔ x ∉ C.carrier := by
  have ac : x ∈ orderedPrefix C h.val → x ∈ C.carrier :=
    fun hh => orderedPrefix_subset C h.val hh
  have bc : x ∈ orderedPrefix C (h.val+1) → x ∈ C.carrier :=
    fun hh => orderedPrefix_subset C (h.val+1) hh
  by_cases a : x ∈ orderedPrefix C h.val <;>
    by_cases b : x ∈ orderedPrefix C (h.val+1) <;>
    by_cases c : x ∈ C.carrier <;>
    simp [dominantRole,a,b,c] at ac bc ⊢

theorem ordered_transfer_big_between (hA : Oriented A) (C D : OrderedWeightedCopy A w)
    {h i j : Fin q}
    (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part j)
    (ij : i < j) (ne : C.part h ≠ D.part h) : i ≤ h ∧ h ≤ j := by
  constructor
  · by_contra hn
    have e : h < i := lt_of_not_ge hn
    exact ne (ordered_big_eq_of_same_side C D hA lost gain (Or.inr ⟨e,e.trans ij⟩))
  · by_contra hn
    have e : j < h := lt_of_not_ge hn
    exact ne (ordered_big_eq_of_same_side C D hA lost gain (Or.inl ⟨ij.trans e,e⟩))

theorem ordered_transfer_ne_labels (hA : Oriented A)
    (C D : OrderedWeightedCopy A w) (h : Fin q) (ne : C.part h ≠ D.part h)
    (sameOther : (∀ j, j ≠ h → C.part j = D.part j) → C.part h = D.part h)
    {i j : Fin q} (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part j) : i ≠ j := by
  intro e
  subst j
  have rest := ordered_parts_keep_of_same_transfer C D hA lost gain
  by_cases ih : i = h
  · subst i
    exact ne (sameOther rest)
  · exact ne (rest h (Ne.symm ih))

theorem ordered_transfer_small (C D : OrderedWeightedCopy A w)
    {h i j : Fin q} (dom : ∀ l, l ≠ h → w l < w h)
    (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part j)
    (ij : i ≠ j) : (C.carrier \ D.carrier).card < w h := by
  by_cases e : i = h
  · have ne : j ≠ h := fun g => ij (e.trans g.symm)
    have c := Finset.card_le_card gain
    rw [← C.difference_card_eq D,D.size] at c
    exact c.trans_lt (dom j ne)
  · have c := Finset.card_le_card lost
    rw [C.size] at c
    exact c.trans_lt (dom i e)

structure OrderedTransferCuts (C D : OrderedWeightedCopy A w) (h : Fin q) : Prop where
  left_mono : orderedPrefix C h.val ∩ D.carrier ⊆ orderedPrefix D h.val ∩ C.carrier
  top_mono : orderedPrefix C (h.val+1) ∩ D.carrier ⊆ orderedPrefix D (h.val+1) ∩ C.carrier
  left_into_top : orderedPrefix D h.val ∩ C.carrier ⊆ orderedPrefix C (h.val+1) ∩ D.carrier

theorem ordered_transfer_cuts (hA : Oriented A) (C D : OrderedWeightedCopy A w)
    {h i j : Fin q} (ih : i ≤ h) (hj : h ≤ j)
    (small : (C.carrier \ D.carrier).card < w h)
    (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part j) : OrderedTransferCuts C D h := by
  have lC := orderedPrefix_overlap_balance C D lost h.val
  have lD := orderedPrefix_overlap_balance D C gain h.val
  have uC := orderedPrefix_overlap_balance C D lost (h.val+1)
  have uD := orderedPrefix_overlap_balance D C gain (h.val+1)
  rw [← C.difference_card_eq D] at lD uD
  simp only [ite_eq_right (by omega : ¬ j.val < h.val),Nat.add_zero] at lD
  simp only [ite_eq_left (by omega : i.val < h.val+1)] at uC
  refine ⟨orderedPrefix_overlap_sub hA C D ?_,
    orderedPrefix_overlap_sub hA C D ?_,orderedPrefix_overlap_sub hA D C ?_⟩
  · split_ifs at lC <;> omega
  · split_ifs at uD <;> omega
  · rw [orderedPrefixMass_succ] at uC
    omega

/-- All conclusions consumed by the finite family wrapper for one directed pair.
The endpoint identities concern this pair and are triggered by a big loss/entry;
no equality between arbitrary representatives of a family is assumed. -/
structure DominantPairBridge (C D : OrderedWeightedCopy A w) (h : Fin q) : Prop where
  onArc : LargeRole.OnArc A (dominantRole C h) (dominantRole D h)
  familyArc : largePartArc A (C.part h) (D.part h)
  left_fixed : ∀ x, dominantRole C h x = .big → dominantRole D h x = .omit →
    ∀ y, dominantRole C h y = .left ↔ dominantRole D h y = .left
  right_fixed : ∀ x, dominantRole C h x = .omit → dominantRole D h x = .big →
    ∀ y, dominantRole C h y = .right ↔ dominantRole D h y = .right
  smallDiff : (C.part h \ D.part h).card < (C.part h).card

end OrientedBlowup
