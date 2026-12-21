module

public import problems.oriented_transitive_weight_saturation.lean.weighted_end_cuts
public import problems.oriented_transitive_weight_saturation.lean.small_active_cost
public import problems.oriented_transitive_weight_saturation.lean.unique_max_integration
public import problems.oriented_tournament_blowup_saturation.lean.transitive_component_bridge

@[expose] public section

namespace OrientedBlowup

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {A : V → V → Prop} {q M t : ℕ} {w : Fin q → ℕ}

structure WeightedTransitiveComponentRules (A : V → V → Prop) (f : V → J)
    (w : Fin q → ℕ) (M : ℕ) : Prop where
  onto : Function.Surjective f
  apart : ∀ x y, f x ≠ f y → Adj A x y
  small : ∀ i, (componentSupport f {i}).card ≤ M
  omitted : ∀ C : OrderedWeightedCopy A w, ∃ i : J, ∀ x, x ∉ C.carrier → f x = i
  intact : ∀ (C : OrderedWeightedCopy A w) (i : J),
    (∀ x, f x = i → x ∈ C.carrier) → ∃ j : Fin q, ∀ x, f x = i → x ∈ C.part j

omit [Fintype V] [Fintype J] [DecidableEq J] in
private theorem weighted_walkOn_rank {D : J → J → Prop} {S : Finset J} (g : J → Fin q)
    (step : ∀ i j, arcOn D S i j → g i ≤ g j) {i j : J}
    (p : Relation.ReflTransGen (arcOn D S) i j) : g i ≤ g j := by
  induction p with
  | refl => exact le_rfl
  | tail p h ih => exact ih.trans (step _ _ h)

omit [Fintype J] in
private theorem weighted_component_part {f : V → J}
    (hA : Oriented A) (hr : WeightedTransitiveComponentRules A f w M)
    (hq : 0 < q) (C : OrderedWeightedCopy A w) {d : J}
    (ho : ∀ x, x ∉ C.carrier → f x = d) {S : Finset J} (hd : d ∉ S)
    (hS : StrongOn (componentArc A f) S) : ∃ k, componentSupport f S ⊆ C.part k := by
  classical
  have lab (i : J) : ∃ j : Fin q, i ≠ d → ∀ x, f x = i → x ∈ C.part j := by
    by_cases e : i = d
    · exact ⟨⟨0,hq⟩,fun hn => (hn e).elim⟩
    · obtain ⟨j,hj⟩ := hr.intact C i
          (fun x hx => by by_contra hn; exact e (hx.symm.trans (ho x hn)))
      exact ⟨j,fun _ => hj⟩
  let g : J → Fin q := fun i => Classical.choose (lab i)
  have hg (i : J) (hi : i ≠ d) : ∀ x, f x = i → x ∈ C.part (g i) :=
    Classical.choose_spec (lab i) hi
  have step (i j : J) (hh : arcOn (componentArc A f) S i j) : g i ≤ g j := by
    obtain ⟨hi,hj,_,x,y,hxi,hyj,hxy⟩ := hh
    by_contra hn
    have lt : g j < g i := lt_of_not_ge hn
    have hy := hg j (fun e => hd (e ▸ hj)) y hyj
    have hx := hg i (fun e => hd (e ▸ hi)) x hxi
    exact hA.2 x y hxy ((C.cross _ _ (ne_of_lt lt) y hy x hx).mpr lt)
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have sub : componentSupport f S ⊆ C.part (g i) := by
      intro x hx
      have hh := (componentSupport_mem f).mp hx
      have e : g (f x) = g i := (weighted_walkOn_rank g step (hS _ hh _ hi)).antisymm
          (weighted_walkOn_rank g step (hS _ hi _ hh))
      exact e ▸ hg _ (fun h => hd (h ▸ hh)) x rfl
    exact ⟨g i,sub⟩
  · have eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    refine ⟨⟨0,hq⟩,?_⟩
    rw [eq]
    simp [componentSupport]

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
private theorem weighted_component_complete {f : V → J}
    (apart : ∀ x y, f x ≠ f y → Adj A x y) (onto : Function.Surjective f) :
    Complete (componentArc A f) := by
  intro i j ne
  obtain ⟨x,hx⟩ := onto i
  obtain ⟨y,hy⟩ := onto j
  have nn : f x ≠ f y := by simpa [hx,hy] using ne
  rcases apart x y nn with h | h
  · exact Or.inl ⟨ne,x,y,hx,hy,h⟩
  · exact Or.inr ⟨ne.symm,y,x,hy,hx,h⟩

private theorem weighted_component_support_erase (f : V → J) (i : J) :
    componentSupport f (Finset.univ.erase i) = (componentSupport f {i})ᶜ := by
  classical
  ext x
  simp [componentSupport_mem]

private theorem weighted_component_at_least_three {f : V → J}
    (small : ∀ i, (componentSupport f {i}).card ≤ M)
    (hsize : 2*M < Fintype.card V) : 3 ≤ Fintype.card J := by
  classical
  let R (i : J) := componentSupport f {i}
  have eq : Finset.univ.biUnion R = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact Finset.mem_biUnion.mpr ⟨f x,Finset.mem_univ _,(componentSupport_mem f).mpr
      (Finset.mem_singleton_self _)⟩
  have dis : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint R := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ne ((Finset.mem_singleton.mp ((componentSupport_mem f).mp hx)).symm.trans
      (Finset.mem_singleton.mp ((componentSupport_mem f).mp hy)))
  have ub : Fintype.card V ≤ Fintype.card J*M := by
    rw [← Finset.card_univ,← eq,Finset.card_biUnion dis]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset J))
      (f := fun i => (R i).card) (g := fun _ => M) (fun i _ => small i)
    simpa using h
  by_contra h'
  have hb : Fintype.card J*M ≤ 2*M := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem weighted_component_strong_delete_impossible {f : V → J}
    (hA : Oriented A) (h : GeneralWeightedCoreRules A (TransArc q) w)
    (hr : WeightedTransitiveComponentRules A f w M) (hq : 0 < q)
    (hwM : ∀ i, w i ≤ M) (hsz : 2*M < Fintype.card V) {i : J}
    (hstr : StrongOn (componentArc A f) (Finset.univ.erase i)) : False := by
  classical
  have hn : i ∉ (Finset.univ.erase i : Finset J) := Finset.notMem_erase i _
  obtain ⟨x,hx⟩ := hr.onto i
  obtain ⟨C,hxC⟩ := h.avoid x
  obtain ⟨j,hj⟩ := hr.omitted C
  have eq : j = i := (hj x hxC).symm.trans hx
  obtain ⟨k,hk⟩ := weighted_component_part hA hr hq C hj (show j ∉ Finset.univ.erase i by rwa [eq]) hstr
  have hcard := Finset.card_le_card hk
  rw [weighted_component_support_erase,Finset.card_compl,C.size] at hcard
  have hkM := hwM k
  have small := hr.small i
  omega

omit [Fintype J] [DecidableEq J] in
private theorem weighted_semicomplete_walk_total {D : J → J → Prop} (hc : Complete D) (x y : J) :
    Relation.ReflTransGen D x y ∨ Relation.ReflTransGen D y x := by
  classical
  by_cases eq : x = y
  · exact Or.inl (eq ▸ Relation.ReflTransGen.refl)
  · rcases hc x y eq with h | h
    · exact Or.inl (.single h)
    · exact Or.inr (.single h)

omit [DecidableEq J] in
private theorem weighted_semicomplete_poles {D : J → J → Prop} (hc : Complete D) (hn : Nonempty J) :
    (∃ o : J, ∀ x, Relation.ReflTransGen D o x) ∧
    (∃ p : J, ∀ x, Relation.ReflTransGen D x p) := by
  classical
  have hne : (Finset.univ : Finset J).Nonempty := Finset.univ_nonempty
  constructor
  · let S (o : J) := Finset.univ.filter (fun x => Relation.ReflTransGen D o x)
    have mem (o x : J) : x ∈ S o ↔ Relation.ReflTransGen D o x := by simp [S]
    obtain ⟨o,_,hmax⟩ := Finset.exists_max_image _ (fun j => (S j).card) hne
    refine ⟨o,?_⟩
    intro x
    by_contra hx
    have rev := (weighted_semicomplete_walk_total hc o x).resolve_left hx
    have sub : S o ⊆ S x := fun z hz => (mem x z).mpr (rev.trans ((mem o z).mp hz))
    have eq := Finset.eq_of_subset_of_card_le sub (hmax x (Finset.mem_univ _))
    exact hx ((mem o x).mp (eq.symm ▸ ((mem x x).mpr .refl)))
  · let S (p : J) := Finset.univ.filter (fun x => Relation.ReflTransGen D x p)
    have mem (p x : J) : x ∈ S p ↔ Relation.ReflTransGen D x p := by simp [S]
    obtain ⟨p,_,hmax⟩ := Finset.exists_max_image _ (fun j => (S j).card) hne
    refine ⟨p,?_⟩
    intro x
    by_contra hx
    have rev := (weighted_semicomplete_walk_total hc x p).resolve_left hx
    have sub : S p ⊆ S x := fun z hz => (mem x z).mpr (((mem p z).mp hz).trans rev)
    have eq := Finset.eq_of_subset_of_card_le sub (hmax x (Finset.mem_univ _))
    exact hx ((mem p x).mp (eq.symm ▸ ((mem x x).mpr .refl)))

private noncomputable def weighted_reachesTo (D : J → J → Prop) (o : J) : Finset J := by
  classical
  exact Finset.univ.filter (fun x => Relation.ReflTransGen D x o)

private noncomputable def weighted_reachesFrom (D : J → J → Prop) (p : J) : Finset J := by
  classical
  exact Finset.univ.filter (fun x => Relation.ReflTransGen D p x)

omit [DecidableEq J] in
private theorem weighted_reachesTo_mem {D : J → J → Prop} {o x : J} :
    x ∈ weighted_reachesTo D o ↔ Relation.ReflTransGen D x o := by
  classical
  simp [weighted_reachesTo]

omit [DecidableEq J] in
private theorem weighted_reachesFrom_mem {D : J → J → Prop} {p x : J} :
    x ∈ weighted_reachesFrom D p ↔ Relation.ReflTransGen D p x := by
  classical
  simp [weighted_reachesFrom]

omit [DecidableEq J] in
private theorem weighted_walk_restrict_to {D : J → J → Prop} {o x y : J}
    (p : Relation.ReflTransGen D x y) (hy : Relation.ReflTransGen D y o) :
    Relation.ReflTransGen (arcOn D (weighted_reachesTo D o)) x y := by
  induction p with
  | refl => exact .refl
  | @tail z v p hv ih =>
    have hz : Relation.ReflTransGen D z o := .head hv hy
    exact (ih hz).tail ⟨weighted_reachesTo_mem.mpr hz,weighted_reachesTo_mem.mpr hy,hv⟩

omit [DecidableEq J] in
private theorem weighted_walk_restrict_from {D : J → J → Prop} {o x y : J}
    (p : Relation.ReflTransGen D x y) (hx : Relation.ReflTransGen D o x) :
    Relation.ReflTransGen (arcOn D (weighted_reachesFrom D o)) x y := by
  induction p with
  | refl => exact .refl
  | @tail z v p hv ih =>
    have hz := hx.trans p
    exact ih.tail ⟨weighted_reachesFrom_mem.mpr hz,weighted_reachesFrom_mem.mpr (hz.tail hv),hv⟩

omit [DecidableEq J] in
private theorem weighted_strong_reachesTo {D : J → J → Prop} {o : J}
    (ho : ∀ x, Relation.ReflTransGen D o x) : StrongOn D (weighted_reachesTo D o) := by
  intro x hx y hy
  exact weighted_walk_restrict_to ((weighted_reachesTo_mem.mp hx).trans (ho y)) (weighted_reachesTo_mem.mp hy)

omit [DecidableEq J] in
private theorem weighted_strong_reachesFrom {D : J → J → Prop} {p : J}
    (hp : ∀ x, Relation.ReflTransGen D x p) : StrongOn D (weighted_reachesFrom D p) := by
  intro x hx y hy
  exact weighted_walk_restrict_from ((hp x).trans (weighted_reachesFrom_mem.mp hy)) (weighted_reachesFrom_mem.mp hx)

/-- Glue the semicomplete quotient to the ordered-separator argument. -/

private noncomputable def weightedCycFiber (f : V → Fin 3) (i : Fin 3) : Finset V :=
  Finset.univ.filter (fun x => f x = i)

omit [DecidableEq V] in
private theorem weightedCycFiber_mem (f : V → Fin 3) {i : Fin 3} {x : V} :
    x ∈ weightedCycFiber f i ↔ f x = i := by
  classical
  simp [weightedCycFiber]

omit [Fintype V] [DecidableEq V] in
private theorem weighted_transPart_mono (hA : Oriented A) (C : OrderedWeightedCopy A w)
    {i j : Fin q} {x y : V} (hx : x ∈ C.part i) (hy : y ∈ C.part j) (hxy : A x y) :
    i ≤ j := by
  by_contra hn
  have hh : j < i := lt_of_not_ge hn
  exact hA.2 x y hxy ((C.cross j i (ne_of_lt hh) y hy x hx).mpr hh)

omit [Fintype V] in
private theorem weighted_cycle3_not_all_in_copy (hA : Oriented A) (hq : 2 ≤ q) (hw : ∀ i, 0 < w i)
    (f : V → Fin 3) (hF : ∀ x y, Cycle3Arc (f x) (f y) → A x y)
    (C : OrderedWeightedCopy A w)
    (hAll : ∀ i : Fin 3, ∃ x ∈ C.carrier, f x = i) : False := by
  classical
  obtain ⟨x,hxc,hx⟩ := hAll 0
  obtain ⟨y,hyc,hy⟩ := hAll 1
  obtain ⟨z,hzc,hz⟩ := hAll 2
  obtain ⟨a,hxa⟩ := C.mem_carrier.mp hxc
  obtain ⟨b,hyb⟩ := C.mem_carrier.mp hyc
  obtain ⟨c,hzc'⟩ := C.mem_carrier.mp hzc
  have hab := weighted_transPart_mono hA C hxa hyb (hF x y (Or.inl ⟨hx,hy⟩))
  have hbc := weighted_transPart_mono hA C hyb hzc' (hF y z (Or.inr (Or.inl ⟨hy,hz⟩)))
  have hca := weighted_transPart_mono hA C hzc' hxa (hF z x (Or.inr (Or.inr ⟨hz,hx⟩)))
  have hba := hab.antisymm (hbc.trans hca)
  have sub : C.carrier ⊆ C.part a := by
    intro w hw
    obtain ⟨j,hj⟩ := C.mem_carrier.mp hw
    have vals : f w = 0 ∨ f w = 1 ∨ f w = 2 := by
      generalize f w = i
      fin_cases i <;> decide
    have eq : j = a := by
      rcases vals with hw0 | hw1 | hw2
      · have hb' := weighted_transPart_mono hA C hj hyb (hF w y (Or.inl ⟨hw0,hy⟩))
        have hc' := weighted_transPart_mono hA C hzc' hj (hF z w (Or.inr (Or.inr ⟨hz,hw0⟩)))
        exact (hb'.trans (hba.ge)).antisymm ((hab.trans hbc).trans hc')
      · have ha' := weighted_transPart_mono hA C hxa hj (hF x w (Or.inl ⟨hx,hw1⟩))
        have hc' := weighted_transPart_mono hA C hj hzc' (hF w z (Or.inr (Or.inl ⟨hw1,hz⟩)))
        exact (hc'.trans hca).antisymm ha'
      · have ha' := weighted_transPart_mono hA C hj hxa (hF w x (Or.inr (Or.inr ⟨hw2,hx⟩)))
        have hb' := weighted_transPart_mono hA C hyb hj (hF y w (Or.inr (Or.inl ⟨hy,hw2⟩)))
        exact ha'.antisymm (hab.trans hb')
    exact eq ▸ hj
  have hc : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨j,hj⟩ := exists_ne a
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j)
  exact hj (C.unique_part hu (sub (C.part_subset j hu)))


private theorem weighted_cycle_exception {f : V → Fin 3} (hA : Oriented A)
    (h : GeneralWeightedCoreRules A (TransArc q) w) (hq : 2 ≤ q) (hw : ∀ i, 0 < w i)
    (hsize : Fintype.card V = (∑ i, w i)+t)
    (gonto : Function.Surjective f)
    (hF : ∀ x y, Cycle3Arc (f x) (f y) → A x y)
    (hm : ∀ C : OrderedWeightedCopy A w, ∃ d : Fin 3, ∀ x, x ∉ C.carrier → f x = d)
    (hi : ∀ (C : OrderedWeightedCopy A w) (d : Fin 3),
      (∀ x, f x = d → x ∈ C.carrier) → ∃ j : Fin q, ∀ x, f x = d → x ∈ C.part j)
    (C₀ : OrderedWeightedCopy A w) :
    q = 2 ∧ (∀ i, w i = t) ∧
    (∀ i : Fin 3, (Finset.univ.filter (fun x => f x = i)).card = t) ∧
    (∀ x y, A x y ↔ Cycle3Arc (f x) (f y)) ∧ (arcs A).card = 3*(t*t) := by
  classical
  have fullOmit (C : OrderedWeightedCopy A w) : ∃ i : Fin 3, C.carrierᶜ = weightedCycFiber f i := by
    obtain ⟨i,hh⟩ := hm C
    have sub : C.carrierᶜ ⊆ weightedCycFiber f i := fun x hx =>
      (weightedCycFiber_mem f).mpr (hh x (Finset.mem_compl.mp hx))
    refine ⟨i,Finset.Subset.antisymm sub ?_⟩
    intro x hx
    by_contra hn
    have hxC : x ∈ C.carrier := not_not.mp (Finset.mem_compl.not.mp hn)
    apply weighted_cycle3_not_all_in_copy hA hq hw f hF C
    intro j
    by_cases eq : j = i
    · exact ⟨x,hxC,((weightedCycFiber_mem f).mp hx).trans eq.symm⟩
    · obtain ⟨y,hy⟩ := gonto j
      refine ⟨y,?_,hy⟩
      by_contra hn'
      exact eq (hy.symm.trans ((weightedCycFiber_mem f).mp (sub (Finset.mem_compl.mpr hn'))))
  have deleteFull (i : Fin 3) : ∃ C : OrderedWeightedCopy A w, C.carrierᶜ = weightedCycFiber f i := by
    obtain ⟨x,hx⟩ := gonto i
    obtain ⟨C,hxC⟩ := h.avoid x
    obtain ⟨j,hj⟩ := fullOmit C
    have mem : x ∈ weightedCycFiber f j := hj ▸ Finset.mem_compl.mpr hxC
    have eq : j = i := ((weightedCycFiber_mem f).mp mem).symm.trans hx
    exact ⟨C,eq ▸ hj⟩
  have hfib (i : Fin 3) : (weightedCycFiber f i).card = t := by
    obtain ⟨C,hC⟩ := deleteFull i
    rw [← hC,Finset.card_compl,C.carrier_size,hsize]
    omega
  obtain ⟨d,hd⟩ := fullOmit C₀
  have hpart (b : Fin 3) (bd : b ≠ d) : ∃ j : Fin q, weightedCycFiber f b ⊆ C₀.part j := by
    obtain ⟨j,hj⟩ := hi C₀ b (fun x hx => by
      by_contra hxc
      exact bd (hx.symm.trans ((weightedCycFiber_mem f).mp (hd ▸ Finset.mem_compl.mpr hxc))))
    exact ⟨j,fun x hx => hj x ((weightedCycFiber_mem f).mp hx)⟩
  have hpart' (b : {i : Fin 3 // i ≠ d}) : ∃ j : Fin q, weightedCycFiber f b.val ⊆ C₀.part j :=
    hpart b.val b.property
  let p (b : {i : Fin 3 // i ≠ d}) := Classical.choose (hpart' b)
  have hp (b : {i : Fin 3 // i ≠ d}) : weightedCycFiber f b.val ⊆ C₀.part (p b) :=
    Classical.choose_spec (hpart' b)
  have hpSurj : Function.Surjective p := by
    intro j
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C₀.size]; exact hw j)
    have hfd : f x ≠ d := by
      intro he
      have hh : x ∈ C₀.carrierᶜ := hd.symm ▸ (weightedCycFiber_mem f).mpr he
      exact (Finset.mem_compl.mp hh) (C₀.part_subset j hx)
    exact ⟨⟨f x,hfd⟩, C₀.unique_part (hp ⟨f x,hfd⟩ ((weightedCycFiber_mem f).mpr rfl)) hx⟩
  have hdcard : Fintype.card {i : Fin 3 // i ≠ d} = 2 := by
    rw [Fintype.card_subtype_compl]
    simp
  have q2 : q = 2 := by
    have h := Fintype.card_le_of_surjective p hpSurj
    rw [hdcard,Fintype.card_fin] at h
    omega
  have hpInj : Function.Injective p :=
    (Fintype.bijective_iff_surjective_and_card p).mpr ⟨hpSurj,by rw [hdcard,Fintype.card_fin,q2]⟩ |>.1
  have weights (j : Fin q) : w j = t := by
    obtain ⟨b,hb⟩ := hpSurj j
    have eq : C₀.part j = weightedCycFiber f b.val := by
      refine Finset.Subset.antisymm ?_ (hb ▸ hp b)
      intro x hx
      have hfd : f x ≠ d := by
        intro he
        have hh : x ∈ C₀.carrierᶜ := hd.symm ▸ (weightedCycFiber_mem f).mpr he
        exact (Finset.mem_compl.mp hh) (C₀.part_subset j hx)
      have e : p ⟨f x,hfd⟩ = p b :=
        (C₀.unique_part (hp ⟨f x,hfd⟩ ((weightedCycFiber_mem f).mpr rfl)) hx).trans hb.symm
      exact (weightedCycFiber_mem f).mpr (congrArg Subtype.val (hpInj e))
    rw [← C₀.size,eq,hfib]
  have hr (x y : V) : A x y ↔ Cycle3Arc (f x) (f y) := by
    constructor
    · intro hxy
      have ne : f x ≠ f y := by
        intro he
        obtain ⟨C,hC⟩ := deleteFull (f x)
        have hxC : x ∉ C.carrier := Finset.mem_compl.mp (hC.symm ▸ (weightedCycFiber_mem f).mpr rfl)
        have hyC : y ∉ C.carrier := Finset.mem_compl.mp (hC.symm ▸ (weightedCycFiber_mem f).mpr he.symm)
        exact h.outside C x hxC y hyC (Or.inl hxy)
      rcases cycle3_tournament.2 _ _ ne with hh | hh
      · exact hh
      · exact (hA.2 x y hxy (hF y x hh)).elim
    · exact hF x y
  refine ⟨q2,weights,hfib,hr,?_⟩
  rw [quotient_count f hr hfib,tournament_arcs cycle3_tournament,Fintype.card_fin]
  norm_num

/-- Weighted analogue of the ordered component bridge. The strong case
degenerates to exactly three cyclic blocks; otherwise endpoint cuts splice. -/
theorem weighted_transitive_component_bridge {f : V → J}
    (hA : Oriented A) (h : GeneralWeightedCoreRules A (TransArc q) w)
    (hr : WeightedTransitiveComponentRules A f w M) (hq : 2 ≤ q)
    (hw : ∀ i, 0 < w i) (hwM : ∀ i, w i ≤ M) (hb : 2*M ≤ ∑ i,w i)
    (ht : 0 < t) (hsize : Fintype.card V = (∑ i,w i)+t)
    (C₀ : OrderedWeightedCopy A w) :
    t ≤ 1 ∨ (q = 2 ∧ (∀ i, w i = t) ∧ ∃ g : V → Fin 3,
      (∀ i : Fin 3, (Finset.univ.filter (fun x => g x = i)).card = t) ∧
      (∀ x y, A x y ↔ Cycle3Arc (g x) (g y)) ∧ (arcs A).card = 3*(t*t)) := by
  classical
  let D := componentArc A f
  have hD : Complete D := weighted_component_complete hr.apart hr.onto
  have hloop (i : J) : ¬ D i i := fun h => h.1 rfl
  have big : 2*M < Fintype.card V := by omega
  have jc : 3 ≤ Fintype.card J := weighted_component_at_least_three hr.small big
  have emptyDeletion : ¬ ∃ i : J, StrongOn D (Finset.univ.erase i) := by
    rintro ⟨i,hi⟩
    exact weighted_component_strong_delete_impossible hA h hr (by omega) hwM big hi
  by_cases hStrong : StrongOn D Finset.univ
  · right
    have j3 : Fintype.card J = 3 := by
      by_contra hn
      exact emptyDeletion (semicomplete_strong_delete hD hloop hStrong (by omega))
    obtain ⟨e,he⟩ := (semicomplete_three_or_delete hD hloop hStrong j3).resolve_left emptyDeletion
    let g : V → Fin 3 := fun x => e.symm (f x)
    have hc : ∀ i j, D i j ↔ Cycle3Arc (e.symm i) (e.symm j) := by
      intro i j
      simpa only [e.apply_symm_apply,Cycle3Arc] using he (e.symm i) (e.symm j)
    have cross (x y : V) (hxy : Cycle3Arc (g x) (g y)) : A x y := by
      have dd : D (f x) (f y) := (hc _ _).mpr hxy
      rcases hr.apart x y dd.1 with h | h
      · exact h
      · have rev : D (f y) (f x) := ⟨dd.1.symm,y,x,rfl,rfl,h⟩
        exact (cycle3_tournament.1.2 _ _ hxy ((hc _ _).mp rev)).elim
    have gonto : Function.Surjective g := e.symm.surjective.comp hr.onto
    have om (C : OrderedWeightedCopy A w) : ∃ i : Fin 3, ∀ x, x ∉ C.carrier → g x = i := by
      obtain ⟨j,hj⟩ := hr.omitted C
      exact ⟨e.symm j,fun x hx => congrArg e.symm (hj x hx)⟩
    have intact (C : OrderedWeightedCopy A w) (j : Fin 3)
        (hj : ∀ x, g x = j → x ∈ C.carrier) :
        ∃ i, ∀ x, g x = j → x ∈ C.part i := by
      have tr (x : V) : f x = e j ↔ g x = j := by
        change f x = e j ↔ e.symm (f x) = j
        constructor
        · intro hx
          simpa only [e.symm_apply_apply] using congrArg e.symm hx
        · intro hx
          simpa only [e.apply_symm_apply] using congrArg e hx
      obtain ⟨i,hi⟩ := hr.intact C (e j) (fun x hx => hj x ((tr x).mp hx))
      exact ⟨i,fun x hx => hi x ((tr x).mpr hx)⟩
    obtain ⟨eq,weights,sizes,rel,budget⟩ :=
      weighted_cycle_exception hA h hq hw hsize gonto cross om intact C₀
    exact ⟨eq,weights,g,sizes,rel,budget⟩
  · left
    have outside (S : Finset J) (hs : StrongOn D S) : ∃ j, j ∉ S := by
      by_contra hn
      push Not at hn
      have eq := Finset.eq_univ_of_forall hn
      exact hStrong (eq ▸ hs)
    have supportInPart (S : Finset J) (hs : StrongOn D S) :
        ∃ (C : OrderedWeightedCopy A w) (j : Fin q), componentSupport f S ⊆ C.part j := by
      obtain ⟨d,hd⟩ := outside S hs
      obtain ⟨z,hz⟩ := hr.onto d
      obtain ⟨C,hC⟩ := h.avoid z
      obtain ⟨j,hj⟩ := hr.omitted C
      have he : j = d := (hj z hC).symm.trans hz
      obtain ⟨k,hk⟩ := weighted_component_part hA hr (by omega) C hj
        (show j ∉ S by rwa [he]) hs
      exact ⟨C,k,hk⟩
    have jn : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨⟨o,ho⟩,⟨p,hp⟩⟩ := weighted_semicomplete_poles hD jn
    let S := weighted_reachesTo D o
    let T := weighted_reachesFrom D p
    have Bcut : ForwardCut A (componentSupport f S) := by
      intro x hx y hy
      have hy' : f y ∉ S := fun h => hy ((componentSupport_mem f).mpr h)
      have hx' : f x ∈ S := (componentSupport_mem f).mp hx
      have ne : f x ≠ f y := fun e => hy' (e ▸ hx')
      rcases hr.apart x y ne with h | h
      · exact h
      · have rev : D (f y) (f x) := ⟨ne.symm,y,x,rfl,rfl,h⟩
        exact (hy' (weighted_reachesTo_mem.mpr (.head rev (weighted_reachesTo_mem.mp hx')))).elim
    have Tcut : ForwardCut A (componentSupport f T)ᶜ := by
      intro x hx y hy
      have hx' : f x ∉ T := fun h => Finset.mem_compl.mp hx ((componentSupport_mem f).mpr h)
      have hy' : f y ∈ T := (componentSupport_mem f).mp (not_not.mp (Finset.mem_compl.not.mp hy))
      have ne : f x ≠ f y := fun e => hx' (e.symm ▸ hy')
      rcases hr.apart x y ne with h | h
      · exact h
      · have rev : D (f y) (f x) := ⟨ne.symm,y,x,rfl,rfl,h⟩
        exact (hx' (weighted_reachesFrom_mem.mpr ((weighted_reachesFrom_mem.mp hy').tail rev))).elim
    obtain ⟨x,hx⟩ := hr.onto o
    obtain ⟨y,hy⟩ := hr.onto p
    have hxS : x ∈ componentSupport f S :=
      (componentSupport_mem f).mpr (hx.symm ▸ weighted_reachesTo_mem.mpr .refl)
    have hyT : y ∈ componentSupport f T :=
      (componentSupport_mem f).mpr (hy.symm ▸ weighted_reachesFrom_mem.mpr .refl)
    let z : Fin q := ⟨0,by omega⟩
    let l : Fin q := ⟨q-1,by omega⟩
    have Bsize : (componentSupport f S).card ≤ w z := by
      obtain ⟨G,j,hj⟩ := supportInPart S (weighted_strong_reachesTo ho)
      have eq : j = z := by
        by_contra hn
        have lt : z < j := by
          apply lt_of_le_of_ne (show z ≤ j from Nat.zero_le _)
          exact fun e => hn e.symm
        obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [G.size]; exact hw z)
        have huS : u ∈ componentSupport f S := by
          by_contra hnu
          exact hA.2 x u (Bcut x hxS u hnu) ((G.cross _ _ (ne_of_lt lt) u hu x (hj hxS)).mpr lt)
        exact hn (G.unique_part (hj huS) hu)
      exact (Finset.card_le_card hj).trans (by rw [G.size,eq])
    have Tsize : (componentSupport f T).card ≤ w l := by
      obtain ⟨G,j,hj⟩ := supportInPart T (weighted_strong_reachesFrom hp)
      have eq : j = l := by
        by_contra hn
        have lt : j < l := by
          apply lt_of_le_of_ne _ hn
          change j.val ≤ q-1
          have := j.isLt
          omega
        obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [G.size]; exact hw l)
        have huT : u ∈ componentSupport f T := by
          by_contra hnu
          exact hA.2 u y (Tcut u (Finset.mem_compl.mpr hnu) y
              (fun h => Finset.mem_compl.mp h hyT))
            ((G.cross _ _ (ne_of_lt lt) y (hj hyT) u hu).mpr lt)
        exact hn (G.unique_part (hj huT) hu)
      exact (Finset.card_le_card hj).trans (by rw [G.size,eq])
    obtain ⟨C,hxC⟩ := h.avoid x
    obtain ⟨E,hyE⟩ := h.avoid y
    obtain ⟨i,hi⟩ := hr.omitted C
    obtain ⟨j,hj⟩ := hr.omitted E
    have eqo : i = o := (hi x hxC).symm.trans hx
    have eqp : j = p := (hj y hyE).symm.trans hy
    have omitC : C.carrierᶜ ⊆ componentSupport f S := by
      intro v hv
      apply (componentSupport_mem f).mpr
      rw [hi v (Finset.mem_compl.mp hv),eqo]
      exact weighted_reachesTo_mem.mpr .refl
    have omitE : E.carrierᶜ ⊆ componentSupport f T := by
      intro v hv
      apply (componentSupport_mem f).mpr
      rw [hj v (Finset.mem_compl.mp hv),eqp]
      exact weighted_reachesFrom_mem.mpr .refl
    have hpos : 0 < orderedPrefixMass w 1 := by
      calc
        0 < w z := hw z
        _ ≤ orderedPrefixMass w 1 := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_lt_succ _⟩)
    exact weighted_transitive_two_end_pieces hA h hq hpos hsize Bcut Tcut Bsize Tsize C E omitC omitE

/-- The actual missing-adjacency components satisfy the quotient interface. -/
theorem weighted_transitive_component_packet
    [DecidableEq (missingGraph A).ConnectedComponent]
    (hA : Oriented A) (h : GeneralWeightedCoreRules A (TransArc q) w)
    (ht : 0 < t) (hsize : Fintype.card V = (∑ i,w i)+t)
    (hwM : ∀ i, w i ≤ M) (hM : 0 < M) (hb : 2*M ≤ ∑ i,w i) :
    WeightedTransitiveComponentRules A (missingGraph A).connectedComponentMk w M := by
  classical
  let f := (missingGraph A).connectedComponentMk
  have hc : Complete (TransArc q) := (transArc_tournament q).2
  have onto : Function.Surjective f := fun B => B.ind (fun x => ⟨x,rfl⟩)
  refine ⟨onto,fun x y ne => weighted_distinct_blocks_adj ne,?_,?_,?_⟩
  · intro j
    have eq : componentSupport f {j} = weightedMissingBlock j := by
      ext x
      simp only [componentSupport_mem,Finset.mem_singleton,weightedMissingBlock_mem,f]
    rw [eq,weightedMissingBlock_card]
    exact general_weighted_missing_support_small h hc hwM hA.1 hb hM ht hsize j
  · intro C
    have hc : C.carrierᶜ.card = t := by rw [Finset.card_compl,C.carrier_size,hsize]; omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < C.carrierᶜ.card)
    exact ⟨f x,fun y hy => general_weighted_omit_same_component h C hy (Finset.mem_compl.mp hx)⟩
  · intro C j hC
    obtain ⟨i,hi⟩ := general_weighted_block_in_part C hc j
      (fun x hx => hC x ((weightedMissingBlock_mem j x).mp hx))
    exact ⟨i,fun x hx => hi ((weightedMissingBlock_mem j x).mpr hx)⟩

theorem weighted_transitive_core_balanced_dominance (hA : Oriented A)
    (h : GeneralWeightedCoreRules A (TransArc q) w) (hq : 2 ≤ q)
    (hw : ∀ i, 0 < w i) (hwM : ∀ i, w i ≤ M) (hM : 0 < M) (hb : 2*M ≤ ∑ i,w i)
    (C : OrderedWeightedCopy A w) :
    Fintype.card V ≤ (∑ i,w i)+1 ∨ (q = 2 ∧ ∃ t : ℕ, 2 ≤ t ∧ (∀ i, w i = t) ∧
      ∃ g : V → Fin 3,
      (∀ i : Fin 3, (Finset.univ.filter (fun x => g x = i)).card = t) ∧
      (∀ x y, A x y ↔ Cycle3Arc (g x) (g y)) ∧ (arcs A).card = 3*(t*t)) := by
  classical
  by_cases le : Fintype.card V ≤ (∑ i,w i)+1
  · exact Or.inl le
  let t := Fintype.card V - ∑ i,w i
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hsize : Fintype.card V = (∑ i,w i)+t := by dsimp [t]; omega
  let J := (missingGraph A).ConnectedComponent
  let : Fintype J := Fintype.ofFinite J
  let : DecidableEq J := Classical.decEq J
  obtain left|⟨q2,weights,g,hg,rel,cost⟩ :=
    weighted_transitive_component_bridge (J := J) hA h
      (weighted_transitive_component_packet hA h (by omega : 0 < t) hsize hwM hM hb)
      hq hw hwM hb (by omega : 0 < t) hsize C
  · omega
  · exact Or.inr ⟨q2,t,ht,weights,g,hg,rel,cost⟩

/-- Arc-count dichotomy for literal saturated hosts having two isolated vertices.
In the exceptional case the theorem also identifies the active core. -/
theorem transitive_weighted_two_isolate_classification (hA : Oriented A) (hq : 2 ≤ q)
    (hw : ∀ i, 0 < w i) (large : 3 ≤ ∑ i,w i)
    (sat : GeneralWeightedLiteralSat A (TransArc q) w)
    {a b : V} (ab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b) :
    (arcs A).card = ((∑ i,w i)+1).choose 2 ∨
    (q = 2 ∧ ∃ t : ℕ, 2 ≤ t ∧ (∀ i, w i = t) ∧
      ∃ g : Active A → Fin 3,
      (∀ i : Fin 3, (Finset.univ.filter (fun x => g x = i)).card = t) ∧
      (∀ x y, activeArc A x y ↔ Cycle3Arc (g x) (g y)) ∧ (arcs A).card = 3*(t*t)) := by
  classical
  obtain ⟨initial,rules⟩ := transitive_weighted_core_rules hq hw large sat ab ha hb
  obtain ⟨C⟩ := initial
  have oriented : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  have ne : (Finset.univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) w ne
  have maxi (j : Fin q) : w j ≤ w i := hi j (Finset.mem_univ _)
  by_cases unique : ∀ j, j ≠ i → w j < w i
  · exact Or.inl (transitive_unique_max_count_of_two_isolates hA hq hw large i unique sat ab ha hb)
  · push Not at unique
    obtain ⟨j,hji,hj⟩ := unique
    have eq : w j = w i := (maxi j).antisymm hj
    have ht := C.weight_two_parts_le hji
    rw [eq] at ht
    have hbal : 2*w i ≤ ∑ i,w i := by omega
    obtain small | ⟨q2,t,ht,hEq,g,hg,rel,cost⟩ :=
      weighted_transitive_core_balanced_dominance oriented rules hq hw maxi (hw i) hbal C
    · exact Or.inl (transitive_weighted_tournament_cost_of_small_active hA hq hw large sat ab ha hb small)
    · exact Or.inr ⟨q2,t,ht,hEq,g,hg,rel,(arc_count_active A) ▸ cost⟩

theorem transitive_weighted_lower_of_two_isolates (hA : Oriented A) (hq : 2 ≤ q)
    (hw : ∀ i, 0 < w i) (large : 3 ≤ ∑ i,w i)
    (sat : GeneralWeightedLiteralSat A (TransArc q) w)
    {a b : V} (ab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b) :
    ((∑ i,w i)+1).choose 2 ≤ (arcs A).card := by
  obtain eq | ⟨q2,t,ht,hEq,g,hg,rel,cost⟩ :=
    transitive_weighted_two_isolate_classification hA hq hw large sat ab ha hb
  · exact eq.ge
  · have rwSum : (∑ i,w i) = 2*t := by simp [hEq,q2,Finset.sum_const]
    rw [rwSum,cost,Nat.choose_two_right]
    have hsub : 2*t+1-1 = 2*t := by omega
    rw [hsub]
    have hprod : (2*t+1)*(2*t) ≤ 2*(3*(t*t)) := by
      have hh := Nat.mul_le_mul_right t (show 1 ≤ t by omega)
      nlinarith
    omega

end OrientedBlowup

#print axioms OrientedBlowup.weighted_transitive_component_bridge
#print axioms OrientedBlowup.weighted_transitive_core_balanced_dominance
#print axioms OrientedBlowup.transitive_weighted_two_isolate_classification
#print axioms OrientedBlowup.transitive_weighted_lower_of_two_isolates
