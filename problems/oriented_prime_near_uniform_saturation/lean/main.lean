module

public import problems.oriented_prime_near_uniform_saturation.lean.short_residue
public import problems.oriented_prime_near_uniform_saturation.lean.large_omission
public import problems.oriented_prime_near_uniform_saturation.lean.light_witness

/-! Literal classification and exact eventual costs for nonconstant positive
weights with maximum smaller than twice the minimum on a prime tournament. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ} {u M : ℕ}

namespace WeightedCopy

omit [DecidableEq V] [Fintype I] in
theorem ShortBlockSystem.label_exists {s : ℕ} (P : ShortBlockSystem A Q s) :
    ∃ f : V → I, ∀ i, (Finset.univ.filter (fun x => f x = i)) = P.B i := by
  classical
  let f (x : V) := Classical.choose (P.covers x)
  have fB (x) : x ∈ P.B (f x) := Classical.choose_spec (P.covers x)
  refine ⟨f,fun i => ?_⟩
  ext x
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2 ▸ fB x,fun h => ⟨Finset.mem_univ _,P.unique (fB x) h⟩⟩

omit [DecidableEq I] in
theorem ShortBlockSystem.card_eq {s : ℕ} (P : ShortBlockSystem A Q s) :
    Fintype.card V = Fintype.card I*s := by
  classical
  have full : (Finset.univ : Finset I).biUnion P.B = (Finset.univ : Finset V) := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := P.covers x
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  have pair : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint P.B := by
    intro i _ j _ ij
    exact Finset.disjoint_left.mpr (fun x hi hj => ij (P.unique hi hj))
  rw [← Finset.card_univ,← full,Finset.card_biUnion pair]
  simp [P.size]

theorem ShortBlockSystem.independent_arc_count (hQ : Tournament Q)
    {s : ℕ} (P : ShortBlockSystem A Q s)
    (indep : ∀ i x y, x ∈ P.B i → y ∈ P.B i → ¬ Adj A x y) :
    (arcs A).card = (Fintype.card I).choose 2 * s^2 := by
  classical
  obtain ⟨f,hf⟩ := P.label_exists
  have mem (x : V) : x ∈ P.B (f x) := (hf (f x)) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have rel (x y : V) : A x y ↔ Q (f x) (f y) := by
    by_cases e : f x = f y
    · have hNA := indep (f x) x y (mem x) (e.symm ▸ mem y)
      exact ⟨fun ha => (hNA (Or.inl ha)).elim,fun h => (hQ.1.1 _ (e ▸ h)).elim⟩
    · exact P.cross _ _ e x (mem x) y (mem y)
  rw [quotient_count f rel (fun i => by rw [hf,P.size]),tournament_arcs hQ,pow_two]

end WeightedCopy

omit [DecidableEq I] in
theorem gap_active_tournament_of_small (hA : Oriented A) (hQ : Complete Q)
    (hq : 3 ≤ Fintype.card I) (hw : ∀ i, 0 < w i) (sat : GeneralWeightedLiteralSat A Q w)
    (small : Fintype.card (Active A) ≤ (∑ i,w i)+1) : Tournament (activeArc A) := by
  classical
  refine ⟨⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩,?_⟩
  intro x y ne
  by_contra hn
  have ne' : x.val ≠ y.val := fun e => ne (Subtype.ext e)
  have no : ¬ Adj A x.val y.val := hn
  let B := Insert A x.val y.val
  have hb : Oriented B := insert_oriented hA ne' no
  obtain ⟨C,p,q,pq,hp,hq'⟩ := sat.2 _ _ ne' no
  have oldActive (z : V) (hz : ∃ t, Adj B z t) : ∃ t, Adj A z t := by
    obtain ⟨t,ht⟩ := hz
    rcases ht with (h|⟨he,_⟩)|(h|⟨_,he⟩)
    · exact ⟨t,Or.inl h⟩
    · exact he.symm ▸ x.property
    · exact ⟨t,Or.inr h⟩
    · exact he.symm ▸ y.property
  let support : Finset V := Finset.univ.filter (fun z => ∃ t, Adj A z t)
  have support_sz : support.card = Fintype.card (Active A) := by
    symm
    exact Fintype.card_subtype (fun z => ∃ t, Adj A z t)
  have Ssub : insert p (insert q C.carrier) ⊆ support := by
    intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,oldActive z ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨q,Or.inl pq⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨p,Or.inr pq⟩
    obtain ⟨a,_,_,ha,_⟩ := C.two_neighbors_weighted_base hQ hq hw hz
    exact ⟨a,ha⟩
  have hp' : p ∉ insert q C.carrier := by
    intro h
    rcases Finset.mem_insert.mp h with e|h
    · exact hb.1 p (e.symm ▸ pq)
    · exact hp h
  have lc := Finset.card_le_card Ssub
  rw [Finset.card_insert_of_notMem hp',Finset.card_insert_of_notMem hq',C.carrier_size,support_sz] at lc
  omega

def nearUniformLightCost (q u s : ℕ) : ℕ :=
  if s = u+1 then (q*s).choose 2 else q.choose 2 * s^2

def NearUniformLight (Q : I → I → Prop) (w : I → ℕ) : Prop :=
  ∃ (h : I) (s : ℕ), w h < s ∧ (∀ i, i ≠ h → w i = s) ∧ LightBaseTransitive Q h

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem lightBaseTransitive_of_symmetries (hQ : Tournament Q) {h : I}
    (orb : ∀ i, ∃ e : I ≃ I, WeightedCopy.BaseSymmetry Q e ∧ e i = h) :
    LightBaseTransitive Q h := by
  intro i
  obtain ⟨e,he,ei⟩ := orb i
  refine ⟨e.symm,e.symm_apply_eq.mpr ei.symm,?_⟩
  intro x y
  by_cases ne : x = y
  · subst y
    exact ⟨fun h => (hQ.1.1 _ h).elim,fun h => (hQ.1.1 _ h).elim⟩
  · exact (he.symm x y ne).symm

theorem short_residue_literal_cost (hA : Oriented A) (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hw : ∀ i, 0 < w i) (sat : GeneralWeightedLiteralSat A Q w)
    (rules : GeneralWeightedCoreRules (activeArc A) Q w)
    (C : WeightedCopy (activeArc A) Q w)
    (ht : 0 < C.carrierᶜ.card) (hs : ∀ k, C.carrierᶜ.card < w k) :
    ∃ (h : I) (s : ℕ), w h < s ∧ (∀ i, i ≠ h → w i = s) ∧ LightBaseTransitive Q h ∧
      (arcs A).card = nearUniformLightCost (Fintype.card I) (w h) s := by
  classical
  have hAct : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  obtain ⟨h,P,orb,wei,indep⟩ :=
    WeightedCopy.short_residue_core_decomposition hAct hQ hp hq rules C ht hs
  have tot := P.card_eq
  refine ⟨h,w h + C.carrierᶜ.card,by omega,wei,lightBaseTransitive_of_symmetries hQ orb,?_⟩
  by_cases one : C.carrierᶜ.card = 1
  · have hsiz : Fintype.card (Active A) ≤ (∑ i,w i)+1 := by
      have le := Finset.card_le_univ C.carrier
      rw [C.carrier_size] at le
      rw [Finset.card_compl,C.carrier_size,Nat.sub_eq_iff_eq_add le] at one
      omega
    have hT := gap_active_tournament_of_small hA hQ.2 hq hw sat hsiz
    rw [← arc_count_active A,tournament_arcs hT,tot,nearUniformLightCost,one,ite_eq_left rfl]
  · have h2 : 2 ≤ C.carrierᶜ.card := by omega
    rw [nearUniformLightCost,ite_eq_right (by omega),← arc_count_active A]
    exact P.independent_arc_count hQ (indep h2)


theorem near_uniform_unequal_core (hA : Oriented A) (hQ : Tournament Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (hu : 0 < u)
    (lo : ∀ i, u ≤ w i) (hi : ∀ i, w i ≤ M) (gap : M < 2*u)
    (hmax : ∃ i, w i = M) (diff : ∃ i j, w i ≠ w j)
    (sat : GeneralWeightedLiteralSat A Q w)
    {a b : V} (hab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b) :
    ∃ (h : I) (s : ℕ), w h < s ∧ (∀ i, i ≠ h → w i = s) ∧ LightBaseTransitive Q h ∧
      (arcs A).card = nearUniformLightCost (Fintype.card I) (w h) s := by
  classical
  have two : 2 ≤ u := by
    obtain ⟨i,j,ne⟩ := diff
    have li := lo i
    have lj := lo j
    have hi' := hi i
    have hj' := hi j
    omega
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨C⟩,rules⟩ := general_weighted_sat_core_rules hQ.2 (fun i => two.trans (lo i)) sat hab ha hb
  let t := C.carrierᶜ.card
  have initial (i : I) : 0 < w i := hu.trans_le (lo i)
  have ht : 0 < t := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact initial i)
    obtain ⟨D,hd⟩ := rules.avoid x
    have ne := Finset.card_lt_univ_of_notMem hd
    rw [D.carrier_size] at ne
    change 0 < C.carrierᶜ.card
    rw [Finset.card_compl,C.carrier_size]
    omega
  by_cases large : u ≤ t
  · have size : Fintype.card (Active A) = (∑ i,w i)+t := by
      have le := Finset.card_le_univ C.carrier
      rw [C.carrier_size] at le
      dsimp [t]
      rw [Finset.card_compl,C.carrier_size]
      omega
    obtain ⟨peak,hpeak⟩ := hmax
    have total := gap_weight_two_max_le_total hq lo gap hpeak
    have orient : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
    have shape := gap_large_omission_equal_weights orient hQ hp hq hu lo hi gap large total rules size
    obtain ⟨i,j,ne⟩ := diff
    exact (ne ((shape.1 i).trans (shape.1 j).symm)).elim
  · exact short_residue_literal_cost hA hQ hp hq initial sat rules C ht
      (fun i => (Nat.lt_of_not_ge large).trans_le (lo i))

theorem near_uniform_unequal_exact_at_order (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) {h : I} {s : ℕ} (hu : 0 < u) (us : u < s) (gap : s < 2*u)
    (trans : LightBaseTransitive Q h) (n : ℕ)
    (ncore : Fintype.card I*s ≤ n) (nedge : 2*nearUniformLightCost (Fintype.card I) u s ≤ n) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧ GeneralWeightedLiteralSat B Q (oneLightWeight h s u) ∧
      (arcs B).card = nearUniformLightCost (Fintype.card I) u s) ∧
    (∀ D : Fin n → Fin n → Prop, Oriented D → GeneralWeightedLiteralSat D Q (oneLightWeight h s u) →
      nearUniformLightCost (Fintype.card I) u s ≤ (arcs D).card) := by
  classical
  constructor
  · by_cases eq : s = u+1
    · simpa [nearUniformLightCost,eq] using
        light_finite_witness hQ (by omega) hu true (by simpa using eq) trans n ncore
    · have h2 : u+2 ≤ s := by omega
      simpa [nearUniformLightCost,eq] using
        light_finite_witness hQ (by omega) hu false (by simpa using h2) trans n ncore
  · intro D hD sat
    by_contra smaller
    have nsize : 2*(arcs D).card+2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    obtain ⟨a,b,ab,ha,hb⟩ := two_isolates_of_large (A := D) nsize
    let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j,hj⟩ := exists_ne h
    let v := oneLightWeight h s u
    have vh : v h = u := by simp [v,oneLightWeight]
    have vother (i : I) (ih : i ≠ h) : v i = s := by simp [v,oneLightWeight,ih]
    have vlo (i : I) : u ≤ v i := by
      by_cases eq : i = h
      · simp [eq,vh]
      · rw [vother i eq]
        exact us.le
    have vhi (i : I) : v i ≤ s := by
      by_cases eq : i = h
      · simpa [eq,vh] using us.le
      · simp [vother i eq]
    have diff : ∃ i j, v i ≠ v j := ⟨h,j,by rw [vh,vother j hj]; omega⟩
    obtain ⟨k,s',lt,weights,vt,count⟩ :=
      near_uniform_unequal_core hD hQ hp hq hu vlo vhi gap ⟨j,vother j hj⟩ diff sat ab ha hb
    have eq : k = h := by
      by_contra nh
      have ha' := weights h (fun e => nh e.symm)
      rw [vh] at ha'
      rw [vother k nh,← ha'] at lt
      omega
    subst k
    have eq' : s' = s := (weights j hj).symm.trans (vother j hj)
    rw [eq',vh] at count
    exact smaller count.ge

theorem near_uniform_unequal_linear (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 0 < u)
    (lo : ∀ i, u ≤ w i) (hi : ∀ i, w i ≤ M) (gap : M < 2*u)
    (hmax : ∃ i, w i = M) (diff : ∃ i j, w i ≠ w j)
    (none : ¬ NearUniformLight Q w) (n : ℕ) (hn : (∑ i,w i) ≤ n) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧ GeneralWeightedLiteralSat B Q w ∧
      (arcs B).card ≤ (∑ i,w i)*n) ∧
    (∀ D : Fin n → Fin n → Prop, Oriented D → GeneralWeightedLiteralSat D Q w →
      n ≤ 2*(arcs D).card+1) := by
  constructor
  · have h := weighted_base_linear_upper_at_order (V := Fin n) hQ hq
      (fun i => hu.trans_le (lo i)) (by simpa only [Fintype.card_fin] using hn)
    simpa only [Fintype.card_fin,GeneralWeightedLiteralSat,WeightedBaseLiteralSat,
      GeneralWeightedPlusCopy,WeightedBasePlusCopy] using h
  · intro D hD sat
    by_contra hn
    have nsize : 2*(arcs D).card+2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    obtain ⟨a,b,ab,ha,hb⟩ := two_isolates_of_large (A := D) nsize
    obtain ⟨h,s,lt,weights,vt,_⟩ :=
      near_uniform_unequal_core hD hQ hp hq hu lo hi gap hmax diff sat ab ha hb
    exact none ⟨h,s,lt,weights,vt⟩

end OrientedBlowup

#print axioms OrientedBlowup.short_residue_literal_cost
#print axioms OrientedBlowup.near_uniform_unequal_core
#print axioms OrientedBlowup.near_uniform_unequal_exact_at_order
#print axioms OrientedBlowup.near_uniform_unequal_linear
