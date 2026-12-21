module

public import problems.oriented_double_weight_saturation.lean.parent_sufficiency

/-! Literal witnesses for a single lighter class in a vertex-transitive base. -/

@[expose] public section

namespace OrientedBlowup

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Q : I → I → Prop} {h : I} {s u : ℕ}

def oneLightWeight (h : I) (s u : ℕ) (i : I) : ℕ := if i = h then u else s

def lightCoreArc (Q : I → I → Prop) (s : ℕ) (fill : Bool) (x y : I × Fin s) : Prop :=
  Q x.1 y.1 ∨ (fill = true ∧ x.1 = y.1 ∧ x.2 < y.2)

abbrev LightHost (Q : I → I → Prop) (s : ℕ) (fill : Bool) (X : Type*) :=
  padArc (lightCoreArc Q s fill) X

def LightBaseTransitive (Q : I → I → Prop) (h : I) : Prop :=
  ∀ j, ∃ f : I ≃ I, f h = j ∧ ∀ x y, Q (f x) (f y) ↔ Q x y

omit [Fintype I] [DecidableEq I] in
theorem lightCore_oriented (hQ : Oriented Q) (fill : Bool) :
    Oriented (lightCoreArc Q s fill) := by
  constructor
  · intro x
    rintro (a | ⟨_,_,a⟩)
    · exact hQ.1 _ a
    · exact lt_irrefl _ a
  · intro x y a b
    rcases a with a | ⟨_,e,a⟩
    · rcases b with b | ⟨_,e,_⟩
      · exact hQ.2 _ _ a b
      · exact hQ.1 _ (e ▸ a)
    · rcases b with b | ⟨_,_,b⟩
      · exact hQ.1 _ (e ▸ b)
      · exact (not_lt_of_ge a.le) b

omit [Fintype I] [DecidableEq I] in
theorem lightCore_tournament (hQ : Tournament Q) :
    Tournament (lightCoreArc Q s true) := by
  refine ⟨lightCore_oriented hQ.1 true, ?_⟩
  intro x y e
  by_cases h : x.1 = y.1
  · have ne : x.2 ≠ y.2 := fun hh => e (Prod.ext h hh)
    rcases lt_or_gt_of_ne ne with a|a
    · exact Or.inl (Or.inr ⟨rfl,h,a⟩)
    · exact Or.inr (Or.inr ⟨rfl,h.symm,a⟩)
  · rcases hQ.2 _ _ h with hh|hh
    · exact Or.inl (Or.inl hh)
    · exact Or.inr (Or.inl hh)

theorem oneLightWeight_sum (h : I) (s u : ℕ) :
    (∑ i, oneLightWeight h s u i) = (Fintype.card I-1)*s+u := by
  classical
  have E := Finset.sum_erase_add (Finset.univ : Finset I) (oneLightWeight h s u)
    (Finset.mem_univ h)
  have rest : (∑ i ∈ (Finset.univ : Finset I).erase h, oneLightWeight h s u i) =
      (Fintype.card I-1)*s := by
    calc
      _ = ∑ _i ∈ (Finset.univ : Finset I).erase h, s := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_right (Finset.mem_erase.mp hi).1
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ h)]
  rw [rest,show oneLightWeight h s u h = u by simp [oneLightWeight]] at E
  exact E.symm

section Copies

variable {X : Type*} [DecidableEq X] {fill : Bool}

private theorem light_in_core (hQ : Complete Q) (hq : 2 ≤ Fintype.card I) (hu : 0 < u)
    (hs : u ≤ s) (C : WeightedCopy (LightHost Q s fill X) Q (oneLightWeight h s u))
    {z : (I × Fin s) ⊕ X} (hz : z ∈ C.carrier) :
    ∃ p : I × Fin s, z = Sum.inl p := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,hi⟩ := C.mem_carrier.mp hz
  obtain ⟨j,hji⟩ := exists_ne i
  have hc : 0 < (C.part j).card := by rw [C.size,oneLightWeight]; split <;> omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hc
  have adj : Adj (LightHost Q s fill X) z y := by
    rcases hQ i j hji.symm with e|e
    · exact Or.inl ((C.cross _ _ hji.symm _ hi _ hy).mpr e)
    · exact Or.inr ((C.cross _ _ hji _ hy _ hi).mpr e)
  cases z with
  | inl z => exact ⟨z,rfl⟩
  | inr z => cases y <;> simp [Adj,padArc] at adj

omit [Fintype I] [DecidableEq X] in
private theorem light_block_unique (hQ : Tournament Q)
    (C : WeightedCopy (LightHost Q s false X) Q (oneLightWeight h s u))
    {j : I} {p q : Fin s} {a b : I}
    (hp : Sum.inl (j,p) ∈ C.part a) (hq : Sum.inl (j,q) ∈ C.part b) : a = b := by
  by_contra hn
  have neq : a ≠ b := hn
  rcases hQ.2 a b neq with e|e
  · have H := (C.cross _ _ neq _ hp _ hq).mpr e
    exact hQ.1.1 j (by simpa [padArc, lightCoreArc] using H)
  · have H := (C.cross _ _ neq.symm _ hq _ hp).mpr e
    exact hQ.1.1 j (by simpa [padArc, lightCoreArc] using H)

private def lightPlace (j : I) : Fin s ↪ ((I × Fin s) ⊕ X) :=
  ⟨fun p => .inl (j,p),fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq)⟩

private theorem light_independent_free (hQ : Tournament Q)
    (hq : 2 ≤ Fintype.card I) (hu : 0 < u) (hs : u ≤ s) :
    ¬ GeneralWeightedPlusCopy (LightHost Q s false X) Q (oneLightWeight h s u) := by
  classical
  rintro ⟨C,x,y,hxy,hx,hy⟩
  have choose (i : I) : ∃ z : I × Fin s, Sum.inl z ∈ C.part i := by
    have hc : 0 < (C.part i).card := by rw [C.size,oneLightWeight]; split <;> omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hc
    obtain ⟨p,rfl⟩ := light_in_core hQ.2 hq hu hs C (C.part_subset i ha)
    exact ⟨p,ha⟩
  let p (i : I) := Classical.choose (choose i)
  have hp (i : I) : Sum.inl (p i) ∈ C.part i := Classical.choose_spec (choose i)
  let f (i : I) := (p i).1
  have inj : Function.Injective f := by
    intro i j e
    exact light_block_unique hQ C (hp i) (show Sum.inl (f i,(p j).2) ∈ C.part j from e.symm ▸ hp j)
  have sur : Function.Surjective f := Finite.surjective_of_injective inj
  have loc {i : I} {z : I × Fin s} (hz : Sum.inl z ∈ C.part i) : z.1 = f i := by
    obtain ⟨j,hj⟩ := sur z.1
    have eq : j = i := light_block_unique hQ C (hp j)
      (show Sum.inl (f j,z.2) ∈ C.part i from hj ▸ hz)
    exact hj.symm.trans (congrArg f eq)
  have full (i : I) (ih : i ≠ h) (a : Fin s) :
      Sum.inl (f i,a) ∈ C.carrier := by
    let B : Finset ((I × Fin s) ⊕ X) := Finset.univ.map (lightPlace (X := X) (s := s) (f i))
    have sub : C.part i ⊆ B := by
      intro z hz
      obtain ⟨v,rfl⟩ := light_in_core hQ.2 hq hu hs C (C.part_subset i hz)
      exact Finset.mem_map.mpr ⟨v.2,Finset.mem_univ _,by exact congrArg Sum.inl (Prod.ext (loc hz).symm rfl)⟩
    have eq : C.part i = B := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [C.size]
      simp [B, oneLightWeight, ih]
    exact C.part_subset i (eq.symm ▸ Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  rcases x with x|x <;> rcases y with y|y
  · obtain ⟨i,ei⟩ := sur x.1
    obtain ⟨j,ej⟩ := sur y.1
    have eh : i = h := by
      by_contra e
      have ex : (f i,x.2) = x := Prod.ext ei rfl
      exact hx (ex ▸ full i e x.2)
    have ek : j = h := by
      by_contra e
      have ey : (f j,y.2) = y := Prod.ext ej rfl
      exact hy (ey ▸ full j e y.2)
    have eq : x.1 = y.1 := ei.symm.trans ((congrArg f (eh.trans ek.symm)).trans ej)
    have h' : Q x.1 y.1 := by simpa [padArc, lightCoreArc] using hxy
    exact hQ.1.1 _ (eq ▸ h')
  · exact hxy
  · exact hxy
  · exact hxy

private theorem light_full_free (hQ : Tournament Q) (hq : 2 ≤ Fintype.card I)
    (hu : 0 < u) (hs : s = u+1) :
    ¬ GeneralWeightedPlusCopy (LightHost Q s true X) Q (oneLightWeight h s u) := by
  classical
  rintro ⟨C,x,y,hxy,hx,hy⟩
  let K : Finset ((I × Fin s) ⊕ X) := (Finset.univ : Finset (I × Fin s)).map ⟨Sum.inl,Sum.inl_injective⟩
  have memK (p : I × Fin s) : Sum.inl p ∈ K := Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩
  have ends {a b : (I × Fin s) ⊕ X} (hab : LightHost Q s true X a b) : a ∈ K ∧ b ∈ K := by
    cases a <;> cases b
    · exact ⟨memK _,memK _⟩
    all_goals exact False.elim hab
  have ne : x ≠ y := fun eq => (padArc_oriented X (lightCore_oriented hQ.1 true)).1 x (eq.symm ▸ hxy)
  have sub : insert x (insert y C.carrier) ⊆ K := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (ends hxy).1
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (ends hxy).2
    · obtain ⟨v,rfl⟩ := light_in_core hQ.2 hq hu (by omega) C hz
      exact memK _
  have cnt := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [ne,hx]),Finset.card_insert_of_notMem hy,
    C.carrier_size,oneLightWeight_sum] at cnt
  have ksz : K.card = Fintype.card I*s := by simp [K,Fintype.card_prod]
  have ha : Fintype.card I*s = (Fintype.card I-1)*s+s := by
    calc
      _ = (Fintype.card I-1+1)*s := congrArg (· * s) (by omega)
      _ = _ := by rw [Nat.add_mul,one_mul]
  rw [ksz,ha] at cnt
  omega


private def lightAvoidCopy (f : I ≃ I) (hf : ∀ i j, Q (f i) (f j) ↔ Q i j)
    (S : Finset (Fin s)) (hc : S.card = u) :
    WeightedCopy (LightHost Q s fill X) Q (oneLightWeight h s u) where
  part i := (if i = h then S else Finset.univ).map (lightPlace (f i))
  size i := by
    rw [Finset.card_map,oneLightWeight]
    split <;> simp [hc]
  disjoint i j ne := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,_,ea⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,eb⟩ := Finset.mem_map.mp hy
    exact ne (f.injective (congrArg Prod.fst (Sum.inl.inj (ea.trans eb.symm))))
  cross i j ne x hx y hy := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    have ne' : f i ≠ f j := fun e => ne (f.injective e)
    change (Q (f i) (f j) ∨ (fill = true ∧ f i = f j ∧ a < b)) ↔ Q i j
    simpa [ne'] using hf i j

private theorem lightAvoidCopy_excludes (f : I ≃ I) (hf : ∀ i j, Q (f i) (f j) ↔ Q i j)
    (S : Finset (Fin s)) (hc : S.card = u) {a : (I × Fin s) ⊕ X}
    (avoid : ∀ p : I × Fin s, a = Sum.inl p → p.1 = f h ∧ p.2 ∉ S) :
    a ∉ (lightAvoidCopy (Q := Q) (h := h) (X := X) (fill := fill) f hf S hc).carrier := by
  intro ha
  obtain ⟨i,hi⟩ := (lightAvoidCopy (h := h) f hf S hc).mem_carrier.mp ha
  obtain ⟨t,ht,eq⟩ := Finset.mem_map.mp hi
  have hh := avoid (f i,t) eq.symm
  have hi' : i = h := f.injective hh.1
  subst i
  exact hh.2 (by simpa using ht)

private theorem add_light_from_avoid
    (C : WeightedCopy (LightHost Q s fill X) Q (oneLightWeight h s u))
    {a b : (I × Fin s) ⊕ X} (ha : a ∉ C.carrier) (hb : b ∉ C.carrier) :
    GeneralWeightedPlusCopy (Insert (LightHost Q s fill X) a b) Q (oneLightWeight h s u) := by
  let D : WeightedCopy (Insert (LightHost Q s fill X) a b) Q (oneLightWeight h s u) :=
    ⟨C.part,C.size,C.disjoint,fun i j ne x hx y hy =>
      ⟨fun e => e.elim (fun e => (C.cross i j ne x hx y hy).mp e)
        (fun e => (ha (e.1 ▸ C.part_subset i hx)).elim),
       fun e => Or.inl ((C.cross i j ne x hx y hy).mpr e)⟩⟩
  exact ⟨D,a,b,Or.inr ⟨rfl,rfl⟩,ha,hb⟩

omit [Fintype I] [DecidableEq X] in
private theorem light_missing_constraint (default : I) (hQ : Tournament Q)
    {a b : (I × Fin s) ⊕ X} (ne : a ≠ b) (missing : ¬ Adj (LightHost Q s fill X) a b) :
    ∃ j : I, ∃ E : Finset (Fin s), E.card ≤ (if fill = true then 1 else 2) ∧
      (∀ p : I × Fin s, a = Sum.inl p → p.1 = j ∧ p.2 ∈ E) ∧
      (∀ p : I × Fin s, b = Sum.inl p → p.1 = j ∧ p.2 ∈ E) := by
  rcases a with a|a <;> rcases b with b|b
  · have eq : a.1 = b.1 := by
      by_contra e
      rcases hQ.2 _ _ e with hh|hh
      · exact missing (Or.inl (Or.inl hh))
      · exact missing (Or.inr (Or.inl hh))
    cases fill
    · refine ⟨a.1,{a.2,b.2},?_ ,?_ ,?_⟩
      · simp only [Bool.false_eq_true,ite_false]
        by_cases e : a.2 = b.2 <;> simp [e,Finset.card_insert_of_notMem]
      · intro p e
        have eq := Sum.inl.inj e
        subst p
        simp
      · intro p e
        have q := Sum.inl.inj e
        subst p
        simp [eq]
    · exfalso
      exact missing ((lightCore_tournament (Q := Q) (s := s) hQ).2 _ _
        (fun e => ne (congrArg Sum.inl e)))
  · refine ⟨a.1,{a.2},by cases fill <;> simp,?_ ,?_⟩
    · intro p e
      have eq := Sum.inl.inj e
      subst p
      simp
    · intro p e
      cases e
  · refine ⟨b.1,{b.2},by cases fill <;> simp,?_ ,?_⟩
    · intro p e
      cases e
    · intro p e
      have eq := Sum.inl.inj e
      subst p
      simp
  · refine ⟨default,∅,by cases fill <;> simp,?_ ,?_⟩
    · intro p e
      cases e
    · intro p e
      cases e

theorem light_host_sat (hQ : Tournament Q) (hq : 2 ≤ Fintype.card I)
    (hu : 0 < u) (hs : if fill = true then s = u+1 else u+2 ≤ s)
    (trans : LightBaseTransitive Q h) :
    GeneralWeightedLiteralSat (LightHost Q s fill X) Q (oneLightWeight h s u) := by
  classical
  constructor
  · cases fill
    · exact light_independent_free hQ hq hu (by simp at hs; omega)
    · exact light_full_free hQ hq hu (by simpa using hs)
  · intro a b ne missing
    obtain ⟨j,E,hE,ha,hb⟩ := light_missing_constraint h hQ ne missing
    obtain ⟨f,fh,hf⟩ := trans j
    have sz : u ≤ ((Finset.univ : Finset (Fin s)) \ E).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin]
      cases fill <;> simp at hs hE <;> omega
    obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq sz
    let C : WeightedCopy (LightHost Q s fill X) Q (oneLightWeight h s u) :=
      lightAvoidCopy f hf S card
    have av {x : (I × Fin s) ⊕ X} (e : ∀ p : I × Fin s, x = Sum.inl p → p.1 = j ∧ p.2 ∈ E) :
        x ∉ C.carrier := by
      apply lightAvoidCopy_excludes
      intro p hp
      obtain ⟨A,B⟩ := e p hp
      exact ⟨A.trans fh.symm,fun h => (Finset.mem_sdiff.mp (sub h)).2 B⟩
    exact add_light_from_avoid C (av ha) (av hb)

end Copies

theorem light_independent_arcs (hQ : Tournament Q) (s : ℕ) (X : Type*) [Fintype X] :
    (arcs (LightHost Q s false X)).card = (Fintype.card I).choose 2 * s^2 := by
  classical
  rw [padArc_count]
  have fibres (i : I) :
      ((Finset.univ : Finset (I × Fin s)).filter (fun x => x.1 = i)).card = s := by
    have e : (Finset.univ : Finset (I × Fin s)).filter (fun x => x.1 = i) =
        ({i} : Finset I) ×ˢ (Finset.univ : Finset (Fin s)) := by
      ext z
      rcases z with ⟨a,b⟩
      simp [eq_comm]
    rw [e,Finset.card_product,Finset.card_singleton,Finset.card_univ,Fintype.card_fin,one_mul]
  have h := quotient_count (A := lightCoreArc Q s false) (R := Q)
    Prod.fst (by intro x y; simp [lightCoreArc]) fibres
  rw [h,tournament_arcs hQ,pow_two]

theorem light_tournament_arcs (hQ : Tournament Q) (s : ℕ) (X : Type*) [Fintype X] :
    (arcs (LightHost Q s true X)).card = (Fintype.card I*s).choose 2 := by
  rw [padArc_count,tournament_arcs (lightCore_tournament hQ)]
  simp [Fintype.card_prod]

theorem light_finite_witness (hQ : Tournament Q) (hq : 2 ≤ Fintype.card I)
    (hu : 0 < u) (fill : Bool) (hs : if fill = true then s = u+1 else u+2 ≤ s)
    (trans : LightBaseTransitive Q h) (n : ℕ) (hn : Fintype.card I*s ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧
      GeneralWeightedLiteralSat B Q (oneLightWeight h s u) ∧
      (arcs B).card = if fill = true then (Fintype.card I*s).choose 2
        else (Fintype.card I).choose 2 * s^2 := by
  classical
  let X := Fin (n-Fintype.card I*s)
  let e : (I × Fin s ⊕ X) ≃ Fin n := Fintype.equivOfCardEq (by simp [X]; omega)
  refine ⟨relabel e _,relabel_oriented e (padArc_oriented X (lightCore_oriented hQ.1 fill)),
    general_weighted_relabel_sat e (light_host_sat hQ hq hu hs trans),?_⟩
  rw [relabel_count]
  cases fill
  · simpa using light_independent_arcs hQ s X
  · simpa using light_tournament_arcs hQ s X

end OrientedBlowup

#print axioms OrientedBlowup.light_host_sat
#print axioms OrientedBlowup.light_finite_witness
