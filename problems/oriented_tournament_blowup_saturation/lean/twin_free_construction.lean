module

public import problems.prime_tournament_blowup_saturation.lean.main

@[expose] public section

namespace OrientedBlowup

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype X] [DecidableEq X]
variable {Q : I → I → Prop} {R : J → J → Prop} {s : ℕ}

/-- Distinct vertices with identical incidence from every outside vertex. -/
def TwinPair (R : J → J → Prop) (a b : J) : Prop :=
  a ≠ b ∧ ∀ z, z ≠ a → z ≠ b → (R z a ↔ R z b)

def NoTwinPair (R : J → J → Prop) : Prop := ∀ a b, ¬ TwinPair R a b

private def twinPlace (s : ℕ) (X : Type*) (j : J) (p : Fin s) : (J × Fin s) ⊕ X :=
  Sum.inl (j,p)

private noncomputable def twinCardPlace (s : ℕ) (X : Type*) (j : J) :
    {k : J // k ≠ j} × Fin s ↪ (J × Fin s) ⊕ X :=
  ⟨fun p => twinPlace s X p.1.1 p.2, by
    intro a b h
    have ee : (a.1.1,a.2) = (b.1.1,b.2) := Sum.inl.inj h
    exact Prod.ext (Subtype.ext (congrArg (fun p : J × Fin s => p.1) ee))
      (congrArg (fun p : J × Fin s => p.2) ee)⟩

private noncomputable def twinCardVertices (s : ℕ) (X : Type*) (j : J) :
    Finset ((J × Fin s) ⊕ X) :=
  Finset.univ.map (twinCardPlace s X j)

omit [Fintype X] [DecidableEq X] in
private theorem twinMem_cardVertices {j k : J} {p : Fin s} :
    twinPlace s X k p ∈ twinCardVertices s X j ↔ k ≠ j := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp h
    have e : (a.1.1,a.2) = (k,p) := Sum.inl.inj ha
    have ee : a.1.1 = k := congrArg (fun p : J × Fin s => p.1) e
    exact ee ▸ a.1.2
  · intro ne
    exact Finset.mem_map.mpr ⟨(⟨k,ne⟩,p),Finset.mem_univ _,rfl⟩

omit [DecidableEq I] [Fintype X] [DecidableEq X] in
private theorem twinCard_cardVertices (hc : CommonCard R Q) (j : J) :
    (twinCardVertices s X j).card = Fintype.card I*s := by
  obtain ⟨e,he⟩ := hc j
  simp [twinCardVertices,Fintype.card_prod,← Fintype.card_congr e]

private noncomputable def twinCardAsCopy (hc : CommonCard R Q) (j : J) :
    Copy (Expanded R s X) Q s := by
  classical
  let e := (hc j).choose
  have he := (hc j).choose_spec
  let f (i : I) (p : Fin s) := twinPlace s X (e i).1 p
  refine ⟨fun i => Finset.univ.image (f i),?_,?_,?_⟩
  · intro i
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b eq
      exact congrArg Prod.snd (Sum.inl.inj eq)
  · intro i k hn
    rw [Finset.disjoint_left]
    intro x hxi hxk
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hxk
    have e' : ((e k).1,b) = ((e i).1,a) := Sum.inl.inj h
    exact hn ((e.injective (Subtype.ext (congrArg Prod.fst e'))).symm)
  · intro i k ne x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact (he i k).symm

omit [DecidableEq I] [Fintype X] in
private theorem twinCardAsCopy_carrier (hc : CommonCard R Q) (j : J) :
    (twinCardAsCopy (s := s) (X := X) hc j).carrier = twinCardVertices s X j := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Copy.mem_carrier] at hx
    obtain ⟨i,hi⟩ := hx
    change x ∈ Finset.univ.image (fun p : Fin s => twinPlace s X ((hc j).choose i).1 p) at hi
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
    exact twinMem_cardVertices.mpr ((hc j).choose i).2
  · rw [twinCard_cardVertices hc,Copy.carrier_size]

omit [Fintype J] [Fintype X] in
private theorem twinExpanded_has_no_isolates_in_copy (hQ : Complete Q) (hs : 2 ≤ s)
    (hq : 2 ≤ Fintype.card I) (C : Copy (Expanded R s X) Q s) {x : (J × Fin s) ⊕ X}
    (hx : x ∈ C.carrier) : ∃ j p, x = twinPlace s X j p := by
  rcases x with (⟨j,p⟩ | h)
  · exact ⟨j,p,rfl⟩
  · obtain ⟨y,z,_,hy,_⟩ := C.two_neighbors hQ hs hq hx
    rcases y <;> exact (hy.elim id id).elim

omit [Fintype X] in
private theorem expanded_copy_omits_class_no_twins (hT : Tournament Q) (hP : NoTwinPair R)
    (hs : 2 ≤ s) (hq : 2 ≤ Fintype.card I) (hR : Tournament R)
    (hJ : Fintype.card J = Fintype.card I+1)
    (C : Copy (Expanded R s X) Q s) :
    ∃ j : J, ∀ p : Fin s, twinPlace s X j p ∉ C.carrier := by
  classical
  by_contra hn
  have all (j : J) : ∃ p : Fin s, twinPlace s X j p ∈ C.carrier := by
    by_contra h'
    exact hn ⟨j,fun p hp => h' ⟨p,hp⟩⟩
  let p (j : J) := (all j).choose
  let z (j : J) := twinPlace s X j (p j)
  have hz (j : J) : z j ∈ C.carrier := (all j).choose_spec
  let f (j : J) : I := (C.mem_carrier.mp (hz j)).choose
  have hf (j : J) : z j ∈ C.part (f j) := (C.mem_carrier.mp (hz j)).choose_spec
  have onto : Function.Surjective f := by
    intro i
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size i]; omega)
    obtain ⟨j,b,rfl⟩ := twinExpanded_has_no_isolates_in_copy hT.2 hs (by omega) C (C.part_subset i hx)
    refine ⟨j,?_⟩
    by_contra hne
    obtain h := C.adj_of_classes hT.2 hne (hf j) hx
    exact h.elim (hR.1.1 j) (hR.1.1 j)
  have ni : ¬ Function.Injective f := by
    intro h
    have le := Fintype.card_le_of_injective f h
    omega
  obtain ⟨a,b,eq,ne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    by_contra h
    apply ni
    intro a b eq
    by_contra ne
    exact h ⟨a,b,eq,ne⟩
  let M : Set J := {k | f k = f a}
  have im : IsModule R M := by
    intro j hj x hx y hy
    change f j ≠ f a at hj
    change f x = f a at hx
    change f y = f a at hy
    have e₁ := C.cross (f j) (f x) (by rwa [hx]) (z j) (hf j) (z x) (hf x)
    have e₂ := C.cross (f j) (f y) (by rwa [hy]) (z j) (hf j) (z y) (hf y)
    change R j x ↔ Q (f j) (f x) at e₁
    change R j y ↔ Q (f j) (f y) at e₂
    exact e₁.trans ((by rw [hx,hy] : Q (f j) (f x) ↔ Q (f j) (f y)).trans e₂.symm)
  let f' (j : {j : J // j ≠ b}) := f j.1
  have onto' : Function.Surjective f' := by
    intro i
    obtain ⟨j,hj⟩ := onto i
    by_cases e : j = b
    · exact ⟨⟨a,ne⟩,eq.trans (e ▸ hj)⟩
    · exact ⟨⟨j,e⟩,hj⟩
  have ce : Fintype.card {j : J // j ≠ b} = Fintype.card I := by
    rw [Fintype.card_subtype_compl (fun j => j = b),Fintype.card_subtype_eq,hJ]
    omega
  have inj := ((Fintype.bijective_iff_surjective_and_card f').mpr ⟨onto',ce⟩).1
  apply hP a b
  refine ⟨ne,?_⟩
  intro j hjA hjB
  have hn' : j ∉ M := by
    intro hm
    exact hjA (congrArg Subtype.val (inj (show f' ⟨j,hjB⟩ = f' ⟨a,ne⟩ from hm)))
  exact im j hn' a (show f a = f a from rfl) b (show f b = f a from eq.symm)

omit [Fintype X] in
theorem expanded_sat_no_twins (hT : Tournament Q) (hP : NoTwinPair R) (hs : 2 ≤ s)
    (hq : 2 ≤ Fintype.card I) (hR : Tournament R) (hc : CommonCard R Q)
    (hJ : Fintype.card J = Fintype.card I+1) :
    LiteralSat (Expanded R s X) Q s := by
  classical
  constructor
  · rintro ⟨C,x,y,hxy,hx,hy⟩
    obtain ⟨j,hj⟩ := expanded_copy_omits_class_no_twins hT hP hs hq hR hJ C
    have sub : C.carrier ⊆ twinCardVertices s X j := by
      intro w hw
      obtain ⟨k,p,rfl⟩ := twinExpanded_has_no_isolates_in_copy hT.2 hs (by omega) C hw
      apply twinMem_cardVertices.mpr
      intro e
      exact hj p (e ▸ hw)
    have eq : C.carrier = twinCardVertices s X j :=
      Finset.eq_of_subset_of_card_le sub (by rw [C.carrier_size,twinCard_cardVertices hc])
    rcases x with (⟨a,p⟩ | u) <;> rcases y with (⟨b,q⟩ | v)
    · have ha : a = j := by
        by_contra hn
        exact hx (eq.symm ▸ (twinMem_cardVertices.mpr hn : twinPlace s X a p ∈ twinCardVertices s X j))
      have hb : b = j := by
        by_contra hn
        exact hy (eq.symm ▸ (twinMem_cardVertices.mpr hn : twinPlace s X b q ∈ twinCardVertices s X j))
      exact hR.1.1 j (by simpa [Expanded,ha,hb] using hxy)
    · exact hxy
    · exact hxy
    · exact hxy
  · intro x y he hn
    have jex : ∃ j : J, x ∉ twinCardVertices s X j ∧ y ∉ twinCardVertices s X j := by
      rcases x with (⟨a,p⟩ | u) <;> rcases y with (⟨b,q⟩ | v)
      · have ae : a = b := by
          by_contra nne
          exact hn (hR.2 a b nne)
        exact ⟨a,fun h => (twinMem_cardVertices.mp h) rfl,fun h => (twinMem_cardVertices.mp h) ae.symm⟩
      · exact ⟨a,fun h => (twinMem_cardVertices.mp h) rfl,fun h => by
          obtain ⟨z,_,he⟩ := Finset.mem_map.mp h; cases he⟩
      · refine ⟨b,?_,?_⟩
        · intro h
          obtain ⟨z,_,he⟩ := Finset.mem_map.mp h
          cases he
        · exact fun h => (twinMem_cardVertices.mp h) rfl
      · have hpos : 0 < Fintype.card J := by omega
        obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
        refine ⟨j,?_ ,?_⟩ <;> intro hh <;> obtain ⟨z,_,he⟩ := Finset.mem_map.mp hh <;> cases he
    obtain ⟨j,hx,hy⟩ := jex
    let C₀ := twinCardAsCopy (s := s) (X := X) hc j
    let C : Copy (Insert (Expanded R s X) x y) Q s :=
      ⟨C₀.part,C₀.size,C₀.disjoint,fun i k ne a ha b hb =>
        ⟨fun h => h.elim (fun h => (C₀.cross i k ne a ha b hb).mp h)
          (fun h => (hx (by
            rw [← twinCardAsCopy_carrier hc j]; exact h.1 ▸ C₀.part_subset i ha)).elim),
         fun h => Or.inl ((C₀.cross i k ne a ha b hb).mpr h)⟩⟩
    have hcar : C.carrier = twinCardVertices s X j := twinCardAsCopy_carrier (s := s) (X := X) hc j
    exact ⟨C,x,y,Or.inr ⟨rfl,rfl⟩,
      fun h => hx (hcar ▸ h),fun h => hy (hcar ▸ h)⟩


end OrientedBlowup


namespace OrientedBlowup

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq X]
variable {Q : I → I → Prop} {R : J → J → Prop} {s : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem TwinPair.outgoing (hR : Tournament R) {a b z : J} (h : TwinPair R a b)
    (ha : z ≠ a) (hb : z ≠ b) : R a z ↔ R b z := by
  constructor
  · intro az
    rcases hR.2 b z hb.symm with bz | zb
    · exact bz
    · exact (hR.1.2 a z az ((h.2 z ha hb).mpr zb)).elim
  · intro bz
    rcases hR.2 a z ha.symm with az | za
    · exact az
    · exact (hR.1.2 b z bz ((h.2 z ha hb).mp za)).elim

/- A twin in the parent allows one pattern vertex to move to the
    second part, leaving a disjoint edge between the two twin parts. -/
omit [Fintype J] in
theorem expanded_plus_of_twin (hR : Tournament R) (hc : CommonCard R Q)
    (hs : 2 ≤ s) {a b : J} (htw : TwinPair R a b) :
    PlusCopy (Expanded R s X) Q s := by
  classical
  obtain ⟨e,he⟩ := hc b
  let i₀ : I := e.symm ⟨a,htw.1⟩
  let k₀ : Fin s := ⟨0,by omega⟩
  let k₁ : Fin s := ⟨1,by omega⟩
  have kNe : k₀ ≠ k₁ := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 1 at hh
    omega
  have e₀ : (e i₀).1 = a := by
    dsimp [i₀]
    simp
  let g (z : I × Fin s) : J × Fin s :=
    if z = (i₀,k₀) then (b,k₀) else ((e z.1).1,z.2)
  have gInj : Function.Injective g := by
    intro x y heq
    by_cases hx : x = (i₀,k₀) <;> by_cases hy : y = (i₀,k₀)
    · exact hx.trans hy.symm
    · simp [g,hx,hy] at heq
      have hh := heq.1
      exact ((e y.1).2 hh.symm).elim
    · simp [g,hx,hy] at heq
      have hh := heq.1
      exact ((e x.1).2 hh).elim
    · simp [g,hx,hy] at heq
      exact Prod.ext (e.injective (Subtype.ext heq.1)) heq.2
  have move (i j : I) (hn : i ≠ j) (p r : Fin s) :
      R (g (i,p)).1 (g (j,r)).1 ↔ Q i j := by
    by_cases hi : (i,p) = (i₀,k₀) <;> by_cases hj : (j,r) = (i₀,k₀)
    · exact (hn ((congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm)).elim
    · have aI : (e i).1 = a := (congrArg (fun z => (e z).1) (congrArg Prod.fst hi)).trans e₀
      have other : (e j).1 ≠ a := fun h =>
        hn (e.injective (Subtype.ext (aI.trans h.symm)))
      change R (if (i,p) = (i₀,k₀) then (b,k₀) else ((e i).1,p)).1
          (if (j,r) = (i₀,k₀) then (b,k₀) else ((e j).1,r)).1 ↔ Q i j
      rw [ite_eq_left hi,ite_eq_right hj]
      exact ((htw.outgoing hR other (e j).2).symm.trans (aI ▸ (he i j).symm))
    · have aJ : (e j).1 = a := (congrArg (fun z => (e z).1) (congrArg Prod.fst hj)).trans e₀
      have other : (e i).1 ≠ a := fun h =>
        hn (e.injective (Subtype.ext (h.trans aJ.symm)))
      change R (if (i,p) = (i₀,k₀) then (b,k₀) else ((e i).1,p)).1
          (if (j,r) = (i₀,k₀) then (b,k₀) else ((e j).1,r)).1 ↔ Q i j
      rw [ite_eq_right hi,ite_eq_left hj]
      exact ((htw.2 _ other (e i).2).symm.trans (aJ ▸ (he i j).symm))
    · simpa only [g,ite_eq_right hi,ite_eq_right hj] using (he i j).symm
  let img (i : I) (p : Fin s) : (J × Fin s) ⊕ X := Sum.inl (g (i,p))
  let C : Copy (Expanded R s X) Q s :=
    { part := fun i => Finset.univ.image (img i)
      size := by
        intro i
        rw [Finset.card_image_of_injective]
        · simp
        · intro x y h
          exact congrArg Prod.snd (gInj (Sum.inl.inj h))
      disjoint := by
        intro i j hn
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨r,_,e'⟩ := Finset.mem_image.mp hy
        exact hn (congrArg Prod.fst (gInj (Sum.inl.inj e')).symm)
      cross := by
        intro i j hn x hx y hy
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hy
        exact move i j hn p r }
  let u := twinPlace s X a k₀
  let v := twinPlace s X b k₁
  have hu : u ∉ C.carrier := by
    intro h
    obtain ⟨i,hi⟩ := C.mem_carrier.mp h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hi
    have hh : g (i,p) = (a,k₀) := Sum.inl.inj hp
    by_cases e' : (i,p) = (i₀,k₀)
    · simp only [g,ite_eq_left e'] at hh
      exact htw.1 (congrArg Prod.fst hh).symm
    · simp only [g,ite_eq_right e'] at hh
      exact e' (Prod.ext (e.injective (Subtype.ext ((congrArg Prod.fst hh).trans e₀.symm)))
        (congrArg (fun z : J × Fin s => z.2) hh))
  have hv : v ∉ C.carrier := by
    intro h
    obtain ⟨i,hi⟩ := C.mem_carrier.mp h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hi
    have hh : g (i,p) = (b,k₁) := Sum.inl.inj hp
    by_cases e' : (i,p) = (i₀,k₀)
    · simp only [g,ite_eq_left e'] at hh
      exact kNe (congrArg (fun z : J × Fin s => z.2) hh)
    · simp only [g,ite_eq_right e'] at hh
      exact (e i).2 (congrArg Prod.fst hh)
  rcases hR.2 a b htw.1 with h | h
  · exact ⟨C,u,v,h,hu,hv⟩
  · exact ⟨C,v,u,h,hv,hu⟩

theorem expanded_sat_iff_no_twins (hT : Tournament Q) (hR : Tournament R)
    (hc : CommonCard R Q) (hq : 2 ≤ Fintype.card I) (hs : 2 ≤ s)
    (hJ : Fintype.card J = Fintype.card I+1) :
    LiteralSat (Expanded R s X) Q s ↔ NoTwinPair R := by
  constructor
  · intro hh a b h
    exact hh.1 (expanded_plus_of_twin hR hc hs h)
  · intro h
    exact expanded_sat_no_twins hT h hs hq hR hc hJ

end OrientedBlowup


namespace OrientedBlowup

variable {V I J X : Type*} [Fintype V] [DecidableEq V]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype X] [DecidableEq X]
variable {A : V → V → Prop} {Q : I → I → Prop} {R : J → J → Prop} {s : ℕ}

/- An active core with a uniform quotient cannot have twins in that
    quotient when all vertex-deleted cards are Q. -/
omit [Fintype J] in
theorem no_twins_of_uniform_core (h : CoreRules A Q s) (hR : Tournament R)
    (hc : CommonCard R Q) (hs : 2 ≤ s)
    (f : V → J) (uniform : ∀ x y, A x y ↔ R (f x) (f y))
    (hsize : ∀ i, (Finset.univ.filter (fun x => f x = i)).card = s) :
    NoTwinPair R := by
  classical
  intro a b ht
  let row (i : J) : Finset V := Finset.univ.filter (fun x => f x = i)
  let pick (i : J) : Fin s ≃ ↥(row i) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (row i)).trans (hsize i))).symm
  have lab (i : J) (p : Fin s) : f (pick i p).1 = i := by
    exact (Finset.mem_filter.mp (pick i p).2).2
  let emb : ((J × Fin s) ⊕ Empty) ↪ V :=
    ⟨fun z => z.elim (fun p => (pick p.1 p.2).1) Empty.elim, by
      rintro (⟨i,p⟩|u) (⟨j,r⟩|v) heq
      · have hb : (pick i p).1 = (pick j r).1 := heq
        have eq : i = j := by simpa only [lab] using congrArg f hb
        subst j
        exact congrArg Sum.inl (Prod.ext rfl ((pick i).injective (Subtype.ext hb)))
      · exact v.elim
      · exact u.elim
      · exact u.elim⟩
  have hef : ∀ x y, Expanded R s Empty x y ↔ A (emb x) (emb y) := by
    rintro (⟨i,p⟩|u) (⟨j,r⟩|v)
    · change R i j ↔ A (pick i p).1 (pick j r).1
      rw [uniform,lab,lab]
    · exact v.elim
    · exact u.elim
    · exact u.elim
  obtain ⟨D,u,v,huv,hu,hv⟩ :=
    expanded_plus_of_twin (X := Empty) hR hc hs ht
  let C := D.map emb hef
  have hu' : emb u ∉ C.carrier := fun hu' => hu ((D.mem_map_carrier emb hef).mp hu')
  have hv' : emb v ∉ C.carrier := fun hv' => hv ((D.mem_map_carrier emb hef).mp hv')
  exact h.outside C (emb u) hu' (emb v) hv' (Or.inl ((hef _ _).mp huv))

omit [DecidableEq X] in
theorem expanded_arc_count (hR : Tournament R) :
    (arcs (Expanded R s X)).card = (Fintype.card J).choose 2*(s*s) := by
  classical
  let B : (J × Fin s) → (J × Fin s) → Prop := fun x y => R x.1 y.1
  let emb : ((J × Fin s) × (J × Fin s)) ↪
      (((J × Fin s) ⊕ X) × ((J × Fin s) ⊕ X)) :=
    ⟨fun p => (Sum.inl p.1,Sum.inl p.2),fun x y h =>
      Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))⟩
  have eq : arcs (Expanded R s X) = (arcs B).map emb := by
    ext xy
    constructor
    · rcases xy with ⟨x,y⟩
      rcases x with a|a <;> rcases y with b|b <;> intro hx
      · exact Finset.mem_map.mpr ⟨(a,b),mem_arcs.mpr
          ((mem_arcs (A := Expanded R s X)).mp hx),rfl⟩
      · exact False.elim (mem_arcs.mp hx)
      · exact False.elim (mem_arcs.mp hx)
      · exact False.elim (mem_arcs.mp hx)
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact mem_arcs.mpr ((mem_arcs (A := B)).mp hp)
  have size (i : J) : (Finset.univ.filter (fun x : J × Fin s => x.1 = i)).card = s := by
    let e : Fin s ↪ J×Fin s := ⟨fun p => (i,p),fun p r h => congrArg Prod.snd h⟩
    have eq : (Finset.univ.filter (fun x : J × Fin s => x.1 = i)) =
        Finset.univ.map e := by
      ext p
      rcases p with ⟨j,k⟩
      constructor
      · intro h
        have hji := (Finset.mem_filter.mp h).2
        exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,Prod.ext hji.symm rfl⟩
      · intro h
        obtain ⟨z,_,he⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrArg Prod.fst he).symm⟩
    simp [eq]
  rw [eq,Finset.card_map,quotient_count Prod.fst (fun _ _ => Iff.rfl) size,tournament_arcs hR]

def HasTwinFreeCompletion (Q : I → I → Prop) : Prop :=
  ∃ R : Fin (Fintype.card I+1) → Fin (Fintype.card I+1) → Prop,
    Tournament R ∧ CommonCard R Q ∧ NoTwinPair R

theorem literal_sat_converse_no_twins (hT : Tournament Q)
    (hs : 2 ≤ s) (hq : 2 ≤ Fintype.card I) (hc : HasTwinFreeCompletion Q)
    {a b : X} (_hab : a ≠ b) :
    ∃ B : ((Fin (Fintype.card I+1) × Fin s) ⊕ X) → ((Fin (Fintype.card I+1) × Fin s) ⊕ X) → Prop,
      Oriented B ∧ LiteralSat B Q s ∧ Isolated B (Sum.inr a) ∧ Isolated B (Sum.inr b) ∧
        (arcs B).card = s*s*(Fintype.card I+1).choose 2 := by
  obtain ⟨R,hR,hcard,htwin⟩ := hc
  let B := Expanded R s X
  have hB := expanded_oriented (s := s) (X := X) hR.1
  have hsat : LiteralSat B Q s := expanded_sat_no_twins hT htwin hs hq hR hcard (Fintype.card_fin _)
  have hiso (x : X) : Isolated B (Sum.inr x) := by
    rintro (y|y) h
    · exact h.elim id id
    · exact h.elim id id
  have hcnt := expanded_arc_count (s := s) (X := X) hR
  rw [Fintype.card_fin,Nat.mul_comm] at hcnt
  exact ⟨B,hB,hsat,hiso a,hiso b,hcnt⟩

end OrientedBlowup


namespace OrientedBlowup

variable {V I J K : Type*} [Fintype V] [DecidableEq V]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A : V → V → Prop} {Q : I → I → Prop} {R : J → J → Prop} {s : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem twinPair_iff_module_pair {a b : J} :
    TwinPair R a b ↔ a ≠ b ∧ IsModule R ({a,b} : Set J) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro z hz x hx y hy
    have za : z ≠ a := fun e => hz (by simp [e])
    have zb : z ≠ b := fun e => hz (by simp [e])
    have hxy := h.2 z za zb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Iff.rfl
    · exact hxy
    · exact hxy.symm
    · exact Iff.rfl
  · intro h
    refine ⟨h.1,?_⟩
    intro z ha hb
    exact h.2 z (by simp [ha,hb]) a (by simp) b (by simp)

omit [Fintype J] [DecidableEq J] in
theorem noTwins_transport (e : J ≃ K) (h : NoTwinPair R) :
    NoTwinPair (fun i j => R (e.symm i) (e.symm j)) := by
  intro a b ht
  apply h (e.symm a) (e.symm b)
  refine ⟨fun ne => ht.1 (e.symm.injective ne),?_⟩
  intro z za zb
  have ea : e z ≠ a := fun h => za (by simpa using congrArg e.symm h)
  have eb : e z ≠ b := fun h => zb (by simpa using congrArg e.symm h)
  simpa only [e.symm_apply_apply] using ht.2 (e z) ea eb

theorem hasTwinFreeCompletion_of_uniform_core (h : CoreRules A Q s) (hR : Tournament R)
    (hc : CommonCard R Q) (hs : 2 ≤ s)
    (f : V → J) (uniform : ∀ x y, A x y ↔ R (f x) (f y))
    (hsize : ∀ i, (Finset.univ.filter (fun x => f x = i)).card = s)
    (hJ : Fintype.card J = Fintype.card I+1) : HasTwinFreeCompletion Q := by
  let e := Fintype.equivFinOfCardEq hJ
  let T (i j : Fin (Fintype.card I+1)) := R (e.symm i) (e.symm j)
  have hRT : Tournament T := ⟨
    ⟨fun i => hR.1.1 _,fun i j h => hR.1.2 _ _ h⟩,
    fun i j h => hR.2 _ _ (fun h' => h (e.symm.injective h'))⟩
  exact ⟨T,hRT,transport_common e _ hc,
    noTwins_transport e (no_twins_of_uniform_core h hR hc hs f uniform hsize)⟩

end OrientedBlowup

