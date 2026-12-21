module

public import problems.oriented_weighted_triangle_saturation.lean.weight_cases_and_cuts
public import problems.oriented_tournament_blowup_saturation.lean.transitive_ordered_cuts

open scoped BigOperators

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {q : ℕ} {w : Fin q → ℕ}

abbrev OrderedWeightedCopy (A : V → V → Prop) (w : Fin q → ℕ) :=
  WeightedCopy A (TransArc q) w

theorem transArc_complete (q : ℕ) : Complete (TransArc q) := fun _ _ h => lt_or_gt_of_ne h

def orderedPrefix (C : OrderedWeightedCopy A w) (k : ℕ) : Finset V :=
  (Finset.univ.filter (fun i : Fin q => i.val < k)).biUnion C.part

def orderedPrefixMass (w : Fin q → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin q => i.val < k), w i

theorem orderedPrefix_mem (C : OrderedWeightedCopy A w) {k : ℕ} {x : V} :
    x ∈ orderedPrefix C k ↔ ∃ i : Fin q, i.val < k ∧ x ∈ C.part i := by
  simp [orderedPrefix]

theorem orderedPrefix_subset (C : OrderedWeightedCopy A w) (k : ℕ) :
    orderedPrefix C k ⊆ C.carrier := by
  intro x hx
  obtain ⟨i,_,hi⟩ := (orderedPrefix_mem C).mp hx
  exact C.part_subset i hi

theorem orderedPrefix_mono (C : OrderedWeightedCopy A w) {k l : ℕ} (h : k ≤ l) :
    orderedPrefix C k ⊆ orderedPrefix C l := by
  intro x hx
  obtain ⟨i,hi,mem⟩ := (orderedPrefix_mem C).mp hx
  exact (orderedPrefix_mem C).mpr ⟨i,hi.trans_le h,mem⟩

theorem orderedPrefix_card (C : OrderedWeightedCopy A w) (k : ℕ) :
    (orderedPrefix C k).card = orderedPrefixMass w k := by
  unfold orderedPrefix orderedPrefixMass
  rw [Finset.card_biUnion]
  · simp [C.size]
  · intro i _ j _ ij
    exact C.disjoint i j ij

theorem orderedPrefix_arc (C : OrderedWeightedCopy A w) {k : ℕ} {x y : V}
    (hx : x ∈ orderedPrefix C k) (hy : y ∈ C.carrier) (n : y ∉ orderedPrefix C k) :
    A x y := by
  obtain ⟨i,hi,hxi⟩ := (orderedPrefix_mem C).mp hx
  obtain ⟨j,hyj⟩ := C.mem_carrier.mp hy
  have hj : k ≤ j.val := Nat.le_of_not_gt (fun h => n ((orderedPrefix_mem C).mpr ⟨j,h,hyj⟩))
  exact (C.cross i j (ne_of_lt (hi.trans_le hj : i.val < j.val)) x hxi y hyj).mpr (hi.trans_le hj)

theorem orderedPrefixMass_succ (w : Fin q → ℕ) (h : Fin q) :
    orderedPrefixMass w (h.val+1) = orderedPrefixMass w h.val + w h := by
  classical
  have hn : h ∉ Finset.univ.filter (fun i : Fin q => i.val < h.val) := by simp
  have eq : Finset.univ.filter (fun i : Fin q => i.val < h.val+1) =
      insert h (Finset.univ.filter (fun i : Fin q => i.val < h.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro a
      by_cases aa : i.val < h.val
      · exact Or.inr aa
      · exact Or.inl (Fin.ext (by omega))
    · rintro (rfl | x) <;> omega
  unfold orderedPrefixMass
  rw [eq,Finset.sum_insert hn,Nat.add_comm]

/-- Difference formula for a prefix on the common support of two copies. -/
theorem orderedPrefix_overlap_balance (C D : OrderedWeightedCopy A w)
    {i : Fin q} (lost : C.carrier \ D.carrier ⊆ C.part i) (k : ℕ) :
    (orderedPrefix C k ∩ D.carrier).card +
      (if i.val < k then (C.carrier \ D.carrier).card else 0) = orderedPrefixMass w k := by
  classical
  have formula : orderedPrefix C k \ D.carrier =
      (if i.val < k then C.carrier \ D.carrier else ∅) := by
    ext x
    by_cases hk : i.val < k
    · simp only [ite_eq_left hk,Finset.mem_sdiff]
      exact ⟨fun h => ⟨orderedPrefix_subset C k h.1,h.2⟩,
        fun h => ⟨(orderedPrefix_mem C).mpr
          ⟨i,hk,lost (Finset.mem_sdiff.mpr h)⟩,h.2⟩⟩
    · simp only [ite_eq_right hk,Finset.mem_sdiff,Finset.notMem_empty,iff_false]
      rintro ⟨hx,hn⟩
      obtain ⟨j,hj,hxj⟩ := (orderedPrefix_mem C).mp hx
      exact hk ((C.unique_part hxj (lost
        (Finset.mem_sdiff.mpr ⟨C.part_subset j hxj,hn⟩))) ▸ hj)
  have hc := Finset.card_sdiff_add_card_inter (orderedPrefix C k) D.carrier
  rw [formula,orderedPrefix_card] at hc
  by_cases hk : i.val < k
  · simp only [ite_eq_left hk] at hc ⊢
    omega
  · simpa only [ite_eq_right hk,Finset.card_empty,Nat.zero_add,Nat.add_zero] using hc

/-- Two prefixes, each restricted to the same common support, compare by rank. -/
theorem orderedPrefix_overlap_sub (hA : Oriented A) (C D : OrderedWeightedCopy A w)
    {k l : ℕ}
    (hle : (orderedPrefix C k ∩ D.carrier).card ≤ (orderedPrefix D l ∩ C.carrier).card) :
    orderedPrefix C k ∩ D.carrier ⊆ orderedPrefix D l ∩ C.carrier := by
  classical
  let S := C.carrier ∩ D.carrier
  let E := orderedPrefix C k ∩ D.carrier
  let F := orderedPrefix D l ∩ C.carrier
  have eS : E ⊆ S := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨orderedPrefix_subset C k a,b⟩
  have fS : F ⊆ S := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨b,orderedPrefix_subset D l a⟩
  have cv {X : Finset V} (h : X ⊆ S) : X ∪ (S \ X) = S := by
    ext x
    have hx : x ∈ X → x ∈ S := fun hz => h hz
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have arcE (x) (hx : x ∈ E) (y) (hy : y ∈ S \ E) : A x y := by
    obtain ⟨hyS,hn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyC,hyD⟩ := Finset.mem_inter.mp hyS
    exact orderedPrefix_arc C (Finset.mem_inter.mp hx).1 hyC
      (fun hh => hn (Finset.mem_inter.mpr ⟨hh,hyD⟩))
  have arcF (x) (hx : x ∈ F) (y) (hy : y ∈ S \ F) : A x y := by
    obtain ⟨hyS,hn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyC,hyD⟩ := Finset.mem_inter.mp hyS
    exact orderedPrefix_arc D (Finset.mem_inter.mp hx).1 hyD
      (fun hh => hn (Finset.mem_inter.mpr ⟨hh,hyC⟩))
  rcases directed_cut_nested hA ((cv eS).trans (cv fS).symm) arcE arcF with h|h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hle).symm.le

theorem orderedPart_iff (C : OrderedWeightedCopy A w) (h : Fin q) (x : V) :
    x ∈ C.part h ↔ x ∈ orderedPrefix C (h.val+1) ∧ x ∉ orderedPrefix C h.val := by
  constructor
  · intro hx
    refine ⟨(orderedPrefix_mem C).mpr ⟨h,by omega,hx⟩,?_⟩
    rintro hh
    obtain ⟨i,hi,xi⟩ := (orderedPrefix_mem C).mp hh
    have e := congrArg Fin.val (C.unique_part xi hx)
    omega
  · rintro ⟨hx,hn⟩
    obtain ⟨i,hi,hx⟩ := (orderedPrefix_mem C).mp hx
    have ge : h.val ≤ i.val :=
      Nat.le_of_not_gt (fun e => hn ((orderedPrefix_mem C).mpr ⟨i,e,hx⟩))
    exact (Fin.ext (by omega : i.val = h.val)) ▸ hx

theorem ordered_overlap_equal_at_rank (C D : OrderedWeightedCopy A w) (hA : Oriented A)
    {i j : Fin q} (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part j) (k : ℕ) (e : i.val < k ↔ j.val < k) :
    orderedPrefix C k ∩ D.carrier = orderedPrefix D k ∩ C.carrier := by
  have hc := orderedPrefix_overlap_balance C D lost k
  have hd := orderedPrefix_overlap_balance D C gain k
  rw [← C.difference_card_eq D] at hd
  have eq : (orderedPrefix C k ∩ D.carrier).card = (orderedPrefix D k ∩ C.carrier).card := by
    by_cases h : i.val < k
    · simp only [ite_eq_left h,ite_eq_left (e.mp h)] at hc hd
      omega
    · simp only [ite_eq_right h,ite_eq_right (fun g => h (e.mpr g))] at hc hd
      omega
  exact Finset.Subset.antisymm (orderedPrefix_overlap_sub hA C D eq.le)
    (orderedPrefix_overlap_sub hA D C eq.ge)

theorem ordered_equal_part_from_two_prefixes (C D : OrderedWeightedCopy A w)
    {h i j : Fin q} (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part j)
    (ih : h ≠ i) (jh : h ≠ j)
    (extL : orderedPrefix C h.val ∩ D.carrier = orderedPrefix D h.val ∩ C.carrier)
    (extT : orderedPrefix C (h.val+1) ∩ D.carrier = orderedPrefix D (h.val+1) ∩ C.carrier) :
    C.part h = D.part h := by
  ext x
  have inC (hx : x ∈ C.part h) : x ∈ D.carrier := by
    by_contra hn
    exact ih (C.unique_part hx (lost (Finset.mem_sdiff.mpr ⟨C.part_subset h hx,hn⟩)))
  have inD (hx : x ∈ D.part h) : x ∈ C.carrier := by
    by_contra hn
    exact jh (D.unique_part hx (gain (Finset.mem_sdiff.mpr ⟨D.part_subset h hx,hn⟩)))
  constructor
  · intro hx
    obtain ⟨htop,hleft⟩ := (orderedPart_iff C h x).mp hx
    apply (orderedPart_iff D h x).mpr
    have hTop : x ∈ orderedPrefix D (h.val+1) ∩ C.carrier := by
      rw [← extT]
      exact Finset.mem_inter.mpr ⟨htop,inC hx⟩
    refine ⟨(Finset.mem_inter.mp hTop).1,?_⟩
    intro hh
    have hLeft : x ∈ orderedPrefix C h.val ∩ D.carrier := by
      rw [extL]
      exact Finset.mem_inter.mpr ⟨hh,C.part_subset h hx⟩
    exact hleft (Finset.mem_inter.mp hLeft).1
  · intro hx
    obtain ⟨htop,hleft⟩ := (orderedPart_iff D h x).mp hx
    apply (orderedPart_iff C h x).mpr
    have hTop : x ∈ orderedPrefix C (h.val+1) ∩ D.carrier := by
      rw [extT]
      exact Finset.mem_inter.mpr ⟨htop,inD hx⟩
    refine ⟨(Finset.mem_inter.mp hTop).1,?_⟩
    intro hh
    have hLeft : x ∈ orderedPrefix D h.val ∩ C.carrier := by
      rw [← extL]
      exact Finset.mem_inter.mpr ⟨hh,D.part_subset h hx⟩
    exact hleft (Finset.mem_inter.mp hLeft).1

theorem ordered_parts_keep_of_same_transfer (C D : OrderedWeightedCopy A w) (hA : Oriented A)
    {i : Fin q} (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part i) :
    ∀ j, j ≠ i → C.part j = D.part j := by
  intro j hj
  exact ordered_equal_part_from_two_prefixes C D lost gain hj hj
    (ordered_overlap_equal_at_rank C D hA lost gain _ Iff.rfl)
    (ordered_overlap_equal_at_rank C D hA lost gain _ Iff.rfl)

theorem ordered_big_eq_of_same_side (C D : OrderedWeightedCopy A w) (hA : Oriented A)
    {h i j : Fin q} (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part j)
    (same : (i < h ∧ j < h) ∨ (h < i ∧ h < j)) : C.part h = D.part h := by
  have left : (i.val < h.val ↔ j.val < h.val) := by
    rcases same with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨fun _ => r,fun _ => l⟩
    · exact ⟨fun ho => (not_lt_of_ge l.le ho).elim,fun ho => (not_lt_of_ge r.le ho).elim⟩
  have top : (i.val < h.val+1 ↔ j.val < h.val+1) := by
    rcases same with ⟨l,r⟩|⟨l,r⟩ <;> omega
  have ih : h ≠ i := by
    rcases same with ⟨l,_⟩|⟨l,_⟩
    · exact (ne_of_lt l).symm
    · exact ne_of_lt l
  have jh : h ≠ j := by
    rcases same with ⟨_,r⟩|⟨_,r⟩
    · exact (ne_of_lt r).symm
    · exact ne_of_lt r
  exact ordered_equal_part_from_two_prefixes C D lost gain ih jh
    (ordered_overlap_equal_at_rank C D hA lost gain _ left)
    (ordered_overlap_equal_at_rank C D hA lost gain _ top)

end OrientedBlowup

#print axioms OrientedBlowup.orderedPrefix_overlap_balance
#print axioms OrientedBlowup.orderedPrefix_overlap_sub
#print axioms OrientedBlowup.ordered_big_eq_of_same_side
