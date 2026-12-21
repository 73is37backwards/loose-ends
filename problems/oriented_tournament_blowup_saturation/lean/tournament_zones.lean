module

public import problems.prime_tournament_blowup_saturation.lean.core
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

@[expose] public section

namespace TournamentZones

variable {V I Z : Type*}

abbrev Reach (A : V → V → Prop) := Relation.ReflTransGen A

/-- Two vertices are in the same strongly connected component iff each reaches the other. -/
def SameSCC (A : V → V → Prop) (x y : V) : Prop :=
  Reach A x y ∧ Reach A y x

/-- The vertex set of the strongly connected component through x. -/
def component (A : V → V → Prop) (x : V) : Set V := {y | SameSCC A x y}

theorem sameSCC_equivalence (A : V → V → Prop) : Equivalence (SameSCC A) where
  refl _ := ⟨.refl,.refl⟩
  symm h := ⟨h.2,h.1⟩
  trans h k := ⟨h.1.trans k.1,k.2.trans h.2⟩

/-- Restrict arcs to a vertex set, retaining the ambient type. -/
def Restrict (A : V → V → Prop) (K : Set V) (x y : V) : Prop :=
  x ∈ K ∧ y ∈ K ∧ A x y

/-- Strong connectivity of the induced relation on K; paths stay within K. -/
def StrongOn (A : V → V → Prop) (K : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ K → y ∈ K → Reach (Restrict A K) x y

private theorem reach_forget {A : V → V → Prop} {K : Set V} {x y : V}
    (h : Reach (Restrict A K) x y) : Reach A x y :=
  Relation.ReflTransGen.mono (r := Restrict A K) (fun _ _ h' => h'.2.2) x y h

private theorem reach_mono_labels [Preorder Z] {A : V → V → Prop} {zone : V → Z}
    (order : ∀ ⦃a b⦄, A a b → zone a ≤ zone b) {x y : V} (h : Reach A x y) :
    zone x ≤ zone y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hab ih => exact ih.trans (order hab)

theorem arcs_nondecreasing [LinearOrder Z] {A : V → V → Prop} {zone : V → Z}
    (asymm : ∀ x y, A x y → ¬ A y x)
    (forward : ∀ ⦃x y⦄, zone x < zone y → A x y) :
    ∀ ⦃x y⦄, A x y → zone x ≤ zone y := by
  intro x y h
  by_contra hn
  exact asymm x y h (forward (lt_of_not_ge hn))

/-- No strongly connected component meets two distinct ordered groups. -/
theorem sameSCC_zone_eq [PartialOrder Z] {A : V → V → Prop} {zone : V → Z}
    (order : ∀ ⦃a b⦄, A a b → zone a ≤ zone b) {x y : V} (h : SameSCC A x y) :
    zone x = zone y :=
  le_antisymm (reach_mono_labels order h.1) (reach_mono_labels order h.2)

theorem component_subset_zone [PartialOrder Z] {A : V → V → Prop} {zone : V → Z}
    (order : ∀ ⦃a b⦄, A a b → zone a ≤ zone b) (x : V) :
    component A x ⊆ {y | zone y = zone x} :=
  fun _ h => (sameSCC_zone_eq order h).symm

/-- An induced strongly connected ordered group is exactly one SCC. -/
theorem component_eq_strong_zone [PartialOrder Z] {A : V → V → Prop} {zone : V → Z}
    (order : ∀ ⦃a b⦄, A a b → zone a ≤ zone b) {x : V}
    (strong : StrongOn A {y | zone y = zone x}) :
    component A x = {y | zone y = zone x} := by
  refine Set.Subset.antisymm (component_subset_zone order x) ?_
  intro y hy
  have hx : x ∈ {y | zone y = zone x} := rfl
  exact ⟨reach_forget (strong hx hy),reach_forget (strong hy hx)⟩

/-- Recognition from a linear partition: if the designated fibres are strong and
strictly larger than s, and every other fibre has at most s vertices, the large
SCCs are exactly the designated fibres. -/
theorem component_large_iff [Finite V] [PartialOrder Z]
    {A : V → V → Prop} {zone : V → Z} {cyclic : Z → Prop} {s : ℕ}
    (order : ∀ ⦃a b⦄, A a b → zone a ≤ zone b)
    (strong : ∀ z, cyclic z → StrongOn A {y | zone y = z})
    (large : ∀ z, cyclic z → s < ({y | zone y = z} : Set V).ncard)
    (small : ∀ z, ¬ cyclic z → ({y | zone y = z} : Set V).ncard ≤ s)
    (x : V) : s < (component A x).ncard ↔ cyclic (zone x) := by
  classical
  by_cases hc : cyclic (zone x)
  · rw [component_eq_strong_zone order (strong _ hc)]
    exact ⟨fun _ => hc, fun h => large _ h⟩
  · have hn := (Set.ncard_le_ncard (component_subset_zone order x)).trans (small _ hc)
    exact ⟨fun h => False.elim ((not_lt_of_ge hn) h),fun h => False.elim (hc h)⟩

/-- Lift a nonempty base path to arbitrary representatives of its endpoints.
Surjectivity is required only on the indicated subset K. -/
theorem lift_transGen {A : V → V → Prop} {Q : I → I → Prop} {fine : V → I} {K : Set I}
    (onto : ∀ i ∈ K, ∃ v, fine v = i)
    (cross : ∀ ⦃u v⦄, Q (fine u) (fine v) → A u v)
    {i j : I} (p : Relation.TransGen (Restrict Q K) i j) :
    ∀ u v, fine u = i → fine v = j →
      Relation.TransGen (Restrict A (fine ⁻¹' K)) u v := by
  induction p with
  | single h =>
      intro u v hu hv
      apply Relation.TransGen.single
      exact ⟨by simpa only [Set.mem_preimage,hu] using h.1,
        by simpa only [Set.mem_preimage,hv] using h.2.1,
        cross (by simpa only [hu,hv] using h.2.2)⟩
  | tail p h ih =>
      intro u v hu hv
      obtain ⟨w,hw⟩ := onto _ h.1
      refine Relation.TransGen.tail (ih u w hu hw) ?_
      exact ⟨by simpa only [Set.mem_preimage,hw] using h.1,
        by simpa only [Set.mem_preimage,hv] using h.2.1,
        cross (by simpa only [hw,hv] using h.2.2)⟩

private theorem transGen_of_reach_ne {A : V → V → Prop} {x y : V}
    (p : Reach A x y) (h : x ≠ y) : Relation.TransGen A x y := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp p with he | hp
  · exact (h he.symm).elim
  · exact hp

/-- If every fine class in a strong base zone has a representative in the
restriction, then the lifted zone is strongly connected. Another index in the
same zone gives a nonempty closed base walk to connect distinct vertices of the
same fine class, so internal host arcs are not assumed. -/
theorem lift_strong {A : V → V → Prop} {Q : I → I → Prop} {fine : V → I} {K : Set I}
    (onto : ∀ i ∈ K, ∃ v, fine v = i)
    (cross : ∀ ⦃u v⦄, Q (fine u) (fine v) → A u v)
    (hK : StrongOn Q K) (wide : ∀ i ∈ K, ∃ j ∈ K, i ≠ j) :
    StrongOn A (fine ⁻¹' K) := by
  classical
  intro u v hu hv
  change fine u ∈ K at hu
  change fine v ∈ K at hv
  have hbase : Relation.TransGen (Restrict Q K) (fine u) (fine v) := by
    by_cases h : fine u = fine v
    · obtain ⟨j,hj,hne⟩ := wide _ hu
      exact (transGen_of_reach_ne (hK hu hj) hne).trans
        (transGen_of_reach_ne (hK hj hv) (fun e => hne (h.trans e.symm)))
    · exact transGen_of_reach_ne (hK hu hv) h
  exact (lift_transGen onto cross hbase u v rfl rfl).to_reflTransGen

/-- Two certified large zones for the same relation and vertex in the same
common restriction identify the same subset, regardless of zone labels. -/
theorem strong_zones_align [PartialOrder Z] {Z' : Type*} [PartialOrder Z']
    {A : V → V → Prop} {left : V → Z} {right : V → Z'} {x : V}
    (ol : ∀ ⦃a b⦄, A a b → left a ≤ left b)
    (orr : ∀ ⦃a b⦄, A a b → right a ≤ right b)
    (sl : StrongOn A {y | left y = left x})
    (sr : StrongOn A {y | right y = right x}) :
    {y | left y = left x} = {y | right y = right x} :=
  (component_eq_strong_zone ol sl).symm.trans (component_eq_strong_zone orr sr)

end TournamentZones


namespace TournamentZones

open OrientedBlowup

variable {V I Z : Type*} [DecidableEq V] [Fintype I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

/-- The fine index of a retained vertex in a copy. -/
noncomputable def copyFine (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier)
    (x : ↥S) : I := Classical.choose (C.mem_carrier.mp (sub x.2))

theorem copyFine_mem (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier) (x : ↥S) :
    x.val ∈ C.part (copyFine C S sub x) :=
  Classical.choose_spec (C.mem_carrier.mp (sub x.2))

theorem copyFine_eq_iff (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier)
    (x : ↥S) (i : I) : copyFine C S sub x = i ↔ x.val ∈ C.part i := by
  constructor
  · intro h
    exact h ▸ copyFine_mem C S sub x
  · intro h
    by_contra hn
    exact Finset.disjoint_left.mp (C.disjoint _ _ hn) (copyFine_mem C S sub x) h

/-- Fewer than s missing vertices cannot delete a whole fine part. -/
theorem copyFine_surjective (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier)
    (loss : (C.carrier \ S).card < s) : Function.Surjective (copyFine C S sub) := by
  classical
  intro i
  have surv : (S ∩ C.part i).Nonempty := by
    by_contra hn
    have incl : C.part i ⊆ C.carrier \ S := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨C.mem_carrier.mpr ⟨i,hx⟩,
        fun h => hn ⟨x,Finset.mem_inter.mpr ⟨h,hx⟩⟩⟩
    have cnt := Finset.card_le_card incl
    rw [C.size] at cnt
    omega
  obtain ⟨x,hx⟩ := surv
  obtain ⟨hxS,hxi⟩ := Finset.mem_inter.mp hx
  exact ⟨⟨x,hxS⟩,(copyFine_eq_iff C S sub _ i).mpr hxi⟩

private theorem fine_cross (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier)
    (loopless : ∀ i, ¬ Q i i) {x y : ↥S}
    (h : Q (copyFine C S sub x) (copyFine C S sub y)) : A x.val y.val := by
  have hne : copyFine C S sub x ≠ copyFine C S sub y :=
    fun e => loopless _ (e ▸ h)
  exact (C.cross _ _ hne _ (copyFine_mem C S sub x) _ (copyFine_mem C S sub y)).mpr h

/-- A nontrivial strongly connected base zone stays strong in the host
restriction to a copy after fewer than s vertices have been lost. Extra arcs
within fine classes are unrestricted. -/
theorem copy_restriction_zone_strong (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier)
    (loss : (C.carrier \ S).card < s) (loopless : ∀ i, ¬ Q i i)
    {K : Set I} (strong : StrongOn Q K) (wide : ∀ i ∈ K, ∃ j ∈ K, i ≠ j) :
    StrongOn (fun x y : ↥S => A x.val y.val) (copyFine C S sub ⁻¹' K) :=
  lift_strong (fun i _ => copyFine_surjective C S sub loss i)
    (by intro x y h; exact fine_cross C S sub loopless h) strong wide

/-- The full zone of a copy spanned by the fine indices K, before restriction. -/
def zoneVertices (C : Copy A Q s) (K : Finset I) : Finset V :=
  K.biUnion C.part

omit [Fintype I] in
theorem zoneVertices_card (C : Copy A Q s) (K : Finset I) :
    (zoneVertices C K).card = K.card * s := by
  unfold zoneVertices
  rw [Finset.card_biUnion]
  · simp [C.size]
  · intro i hi j hj hij
    exact C.disjoint i j hij

private theorem zoneVertices_subset (C : Copy A Q s) (K : Finset I) :
    zoneVertices C K ⊆ C.carrier := by
  intro x hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  exact C.mem_carrier.mpr ⟨i,hi⟩

theorem ncard_retained_zone (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier)
    (K : Finset I) :
    (copyFine C S sub ⁻¹' (K : Set I)).ncard = (zoneVertices C K ∩ S).card := by
  let T : Set ↥S := copyFine C S sub ⁻¹' (K : Set I)
  have he : Subtype.val '' T = (↑(zoneVertices C K ∩ S) : Set V) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨copyFine C S sub a,ha,copyFine_mem C S sub a⟩,a.2⟩
    · intro hx
      obtain ⟨hxZ,hxS⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,hiK,hxi⟩ := Finset.mem_biUnion.mp hxZ
      let a : ↥S := ⟨x,hxS⟩
      have ei := (copyFine_eq_iff C S sub a i).mpr hxi
      have ha : a ∈ T := by
        change copyFine C S sub a ∈ K
        rwa [ei]
      exact ⟨a,ha,rfl⟩
  change T.ncard = _
  rw [← Set.ncard_image_of_injective T Subtype.val_injective,he,Set.ncard_coe_finset]

/-- Every cycle zone with at least two fine indices retains more than s
vertices when fewer than s vertices of the full copy were deleted. -/
theorem retained_zone_large (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier)
    (loss : (C.carrier \ S).card < s) {K : Finset I} (wide : 2 ≤ K.card) :
    s < (copyFine C S sub ⁻¹' (K : Set I)).ncard := by
  rw [ncard_retained_zone C S sub K]
  have hsub : zoneVertices C K \ S ⊆ C.carrier \ S := by
    intro x h
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨zoneVertices_subset C K ha,hb⟩
  have hc := (Finset.card_le_card hsub).trans_lt loss
  have eq := Finset.card_sdiff_add_card_inter (zoneVertices C K) S
  rw [zoneVertices_card] at eq
  have h2 := Nat.mul_le_mul_right s wide
  omega

/-- An ordered singleton-quotient zone cannot exceed s retained vertices. -/
theorem retained_zone_small (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier)
    {K : Finset I} (small : K.card ≤ 1) :
    (copyFine C S sub ⁻¹' (K : Set I)).ncard ≤ s := by
  rw [ncard_retained_zone C S sub K]
  have left : zoneVertices C K ∩ S ⊆ zoneVertices C K :=
    fun _ h => (Finset.mem_inter.mp h).1
  have bound := Finset.card_le_card left
  rw [zoneVertices_card] at bound
  exact bound.trans (by simpa only [one_mul] using Nat.mul_le_mul_right s small)

open Classical in
/-- The fine indices in one ordered zone (singleton fine classes are separate labels). -/
noncomputable def indicesInZone (label : I → Z) (z : Z) : Finset I :=
  Finset.univ.filter (fun i => label i = z)

private theorem mem_indicesInZone (label : I → Z) (z : Z) (i : I) :
    i ∈ indicesInZone label z ↔ label i = z := by
  classical
  simp [indicesInZone]

omit [Fintype I] in
private theorem two_indices (K : Finset I) (h : 2 ≤ K.card) : ∀ i ∈ K, ∃ j ∈ K, i ≠ j := by
  classical
  intro i hi
  by_contra! hnone
  have le : K ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (hnone j hj).symm
  have cnt := Finset.card_le_card le
  simp only [Finset.card_singleton] at cnt
  omega

/-- A linear order on the base zones induces the same order on the common host
restriction, even if extra arcs appear inside individual fine classes. -/
theorem copy_zone_order [LinearOrder Z] (C : Copy A Q s) (S : Finset V)
    (sub : S ⊆ C.carrier) (label : I → Z) (noself : ∀ i, ¬ Q i i)
    (hasymm : ∀ x y, A x y → ¬ A y x)
    (forward : ∀ ⦃i j⦄, label i < label j → Q i j) :
    ∀ ⦃x y : ↥S⦄, A x.val y.val → label (copyFine C S sub x) ≤ label (copyFine C S sub y) := by
  apply arcs_nondecreasing (A := fun x y : ↥S => A x.val y.val)
    (zone := label ∘ copyFine C S sub) (fun x y => hasymm x.val y.val)
  intro x y h
  exact fine_cross C S sub noself (forward h)

/-- Literal recognition of the cyclic zones on any partial copy: their surviving
fibres are exactly the SCCs of size larger than s. The noncyclic levels here are
single fine classes; an acyclic run may contain several consecutive such levels. -/
theorem copy_restriction_large_scc_iff [LinearOrder Z] (C : Copy A Q s) (S : Finset V)
    (sub : S ⊆ C.carrier) (loss : (C.carrier \ S).card < s)
    (label : I → Z) (cyclic : Z → Prop) (noself : ∀ i, ¬ Q i i)
    (hasymm : ∀ x y, A x y → ¬ A y x)
    (forward : ∀ ⦃i j⦄, label i < label j → Q i j)
    (strong : ∀ z, cyclic z → StrongOn Q {i | label i = z})
    (wide : ∀ z, cyclic z → 2 ≤ (indicesInZone label z).card)
    (small : ∀ z, ¬ cyclic z → (indicesInZone label z).card ≤ 1)
    (x : ↥S) :
    (s < (component (fun u v : ↥S => A u.val v.val) x).ncard ↔
      cyclic (label (copyFine C S sub x))) ∧
    (cyclic (label (copyFine C S sub x)) →
      component (fun u v : ↥S => A u.val v.val) x =
        {y | label (copyFine C S sub y) = label (copyFine C S sub x)}) := by
  classical
  let H := fun u v : ↥S => A u.val v.val
  let L := label ∘ copyFine C S sub
  have order (a b : ↥S) (h : H a b) : L a ≤ L b :=
    copy_zone_order C S sub label noself hasymm forward h
  have fill (z : Z) : (copyFine C S sub ⁻¹' (indicesInZone label z : Set I)) =
      {y | L y = z} := by
    ext y
    exact mem_indicesInZone label z (copyFine C S sub y)
  have hs (z : Z) (hz : cyclic z) : StrongOn H {y | L y = z} := by
    have hw : ∀ i ∈ ({i | label i = z} : Set I), ∃ j ∈ ({i | label i = z} : Set I), i ≠ j := by
      intro i hi
      obtain ⟨j,hj,hij⟩ := two_indices _ (wide z hz) _ ((mem_indicesInZone label z i).mpr hi)
      exact ⟨j,(mem_indicesInZone label z j).mp hj,hij⟩
    exact copy_restriction_zone_strong C S sub loss noself (strong z hz) hw
  have big (z : Z) (hz : cyclic z) : s < ({y | L y = z} : Set ↥S).ncard := by
    rw [← fill z]
    exact retained_zone_large C S sub loss (wide z hz)
  have litt (z : Z) (hz : ¬ cyclic z) : ({y | L y = z} : Set ↥S).ncard ≤ s := by
    rw [← fill z]
    exact retained_zone_small C S sub (small z hz)
  exact ⟨component_large_iff (by intro a b h; exact order a b h) hs big litt x,
    fun hz => component_eq_strong_zone (by intro a b h; exact order a b h) (hs _ hz)⟩

end TournamentZones


namespace TournamentZones

variable {V Z : Type*} [Finite V] [LinearOrder Z]

/-- At a small SCC, the purely relational profile of preceding large SCCs,
recorded by all their vertices rather than by any chosen list of labels. -/
def cyclicProfile (A : V → V → Prop) (s : ℕ) (x : V) : Set V :=
  {y | s < (component A y).ncard ∧ A y x}

/-- An acyclic run comprises noncyclic levels with no cyclic level strictly between. -/
def SameAcyclicRun (zone : V → Z) (cyclic : Z → Prop) (x y : V) : Prop :=
  ¬ ∃ z, cyclic z ∧ ((zone x < z ∧ z < zone y) ∨ (zone y < z ∧ z < zone x))

omit [Finite V] in
theorem cyclicProfile_eq_order {A : V → V → Prop} {zone : V → Z} {cyclic : Z → Prop} {s : ℕ}
    (order : ∀ ⦃a b⦄, A a b → zone a ≤ zone b)
    (forward : ∀ ⦃a b⦄, zone a < zone b → A a b)
    (detect : ∀ y, s < (component A y).ncard ↔ cyclic (zone y))
    {x : V} (hx : ¬ cyclic (zone x)) :
    cyclicProfile A s x = {y | cyclic (zone y) ∧ zone y < zone x} := by
  ext y
  change (s < (component A y).ncard ∧ A y x) ↔ (cyclic (zone y) ∧ zone y < zone x)
  rw [detect y]
  constructor
  · intro h
    exact ⟨h.1,lt_of_le_of_ne (order h.2) (fun e => hx (e ▸ h.1))⟩
  · intro h
    exact ⟨h.1,forward h.2⟩

omit [Finite V] in
theorem same_acyclic_run_iff_profile {A : V → V → Prop} {zone : V → Z}
    {cyclic : Z → Prop} {s : ℕ}
    (order : ∀ ⦃a b⦄, A a b → zone a ≤ zone b)
    (forward : ∀ ⦃a b⦄, zone a < zone b → A a b)
    (detect : ∀ y, s < (component A y).ncard ↔ cyclic (zone y))
    (realized : ∀ z, cyclic z → ∃ v, zone v = z)
    {x y : V} (hx : ¬ cyclic (zone x)) (hy : ¬ cyclic (zone y)) :
    SameAcyclicRun zone cyclic x y ↔ cyclicProfile A s x = cyclicProfile A s y := by
  classical
  rw [cyclicProfile_eq_order order forward detect hx,cyclicProfile_eq_order order forward detect hy]
  constructor
  · intro h
    ext v
    change (cyclic (zone v) ∧ zone v < zone x) ↔ (cyclic (zone v) ∧ zone v < zone y)
    constructor
    · rintro ⟨hc,hl⟩
      refine ⟨hc,?_⟩
      by_contra hn
      have hh := lt_of_le_of_ne (le_of_not_gt hn) (fun e => hy (e.symm ▸ hc))
      exact h ⟨zone v,hc,Or.inr ⟨hh,hl⟩⟩
    · rintro ⟨hc,hl⟩
      refine ⟨hc,?_⟩
      by_contra hn
      have hh := lt_of_le_of_ne (le_of_not_gt hn) (fun e => hx (e.symm ▸ hc))
      exact h ⟨zone v,hc,Or.inl ⟨hh,hl⟩⟩
  · intro he
    rintro ⟨z,hz,hxy⟩
    obtain ⟨v,hv⟩ := realized z hz
    rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hmem : v ∈ {v' | cyclic (zone v') ∧ zone v' < zone y} :=
        ⟨hv.symm ▸ hz,hv.symm ▸ h2⟩
      rw [← he] at hmem
      exact (not_lt_of_ge h1.le) (hv ▸ hmem.2)
    · have hmem : v ∈ {v' | cyclic (zone v') ∧ zone v' < zone x} :=
        ⟨hv.symm ▸ hz,hv.symm ▸ h2⟩
      rw [he] at hmem
      exact (not_lt_of_ge h1.le) (hv ▸ hmem.2)

end TournamentZones


namespace TournamentZones

open OrientedBlowup

variable {V I Z : Type*} [DecidableEq V] [Fintype I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

/-- On the common host restriction, the acyclic run of a small vertex is
determined intrinsically by its cyclic profile. In particular different
copy partitions on the same S yield the same equivalence of the small vertices
into consecutive acyclic runs. -/
theorem copy_restriction_same_run_iff_profile [LinearOrder Z]
    (C : Copy A Q s) (S : Finset V) (sub : S ⊆ C.carrier) (loss : (C.carrier \ S).card < s)
    (label : I → Z) (cyclic : Z → Prop) (noself : ∀ i, ¬ Q i i)
    (hasymm : ∀ x y, A x y → ¬ A y x)
    (forward : ∀ ⦃i j⦄, label i < label j → Q i j)
    (strong : ∀ z, cyclic z → StrongOn Q {i | label i = z})
    (wide : ∀ z, cyclic z → 2 ≤ (indicesInZone label z).card)
    (small : ∀ z, ¬ cyclic z → (indicesInZone label z).card ≤ 1)
    {x y : ↥S} (hx : ¬ cyclic (label (copyFine C S sub x)))
    (hy : ¬ cyclic (label (copyFine C S sub y))) :
    SameAcyclicRun (label ∘ copyFine C S sub) cyclic x y ↔
      cyclicProfile (fun u v : ↥S => A u.val v.val) s x =
        cyclicProfile (fun u v : ↥S => A u.val v.val) s y := by
  refine same_acyclic_run_iff_profile ?_ ?_ ?_ ?_ hx hy
  · intro a b h
    exact copy_zone_order C S sub label noself hasymm forward h
  · intro a b h
    exact fine_cross C S sub noself (forward h)
  · intro v
    exact (copy_restriction_large_scc_iff C S sub loss label cyclic noself hasymm
      forward strong wide small v).1
  · intro z hz
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two (wide z hz))
    obtain ⟨v,hv⟩ := copyFine_surjective C S sub loss i
    exact ⟨v,(congrArg label hv).trans ((mem_indicesInZone label z i).mp hi)⟩

end TournamentZones

