module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The active core for balanced independent blow-ups of prime tournaments. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*}

/-- Module uses incidence from each outside vertex. It puts no restriction
    on any arcs inside the subset. -/
def IsModule (A : V → V → Prop) (S : Set V) : Prop :=
  ∀ z, z ∉ S → ∀ x, x ∈ S → ∀ y, y ∈ S → (A z x ↔ A z y)

def IsPrime (Q : I → I → Prop) : Prop :=
  ∀ M : Set I, IsModule Q M → M.Subsingleton ∨ M = Set.univ

/-- At each index there are both incoming and outgoing arcs. The two
    vertices asserted here explicitly differ from the index. -/
def MixedIncidence (Q : I → I → Prop) : Prop :=
  ∀ i, ∃ j k, i ≠ j ∧ i ≠ k ∧ Q i j ∧ ¬ Q i k

structure Partition (A : V → V → Prop) (Q : I → I → Prop) where
  label : V → I
  onto : Function.Surjective label
  cross : ∀ x y, label x ≠ label y → (A x y ↔ Q (label x) (label y))

theorem image_module {A : V → V → Prop} {Q : I → I → Prop}
    (P : Partition A Q) {S : Set V} (hS : IsModule A S) :
    IsModule Q (P.label '' S) := by
  intro i hi j hj k hk
  obtain ⟨z,hz⟩ := P.onto i
  obtain ⟨x,hx,hxj⟩ := hj
  obtain ⟨y,hy,hyk⟩ := hk
  have hzS : z ∉ S := fun h => hi ⟨z,h,hz⟩
  have hzx : P.label z ≠ P.label x := fun e => hi ⟨x,hx,e.symm.trans hz⟩
  have hzy : P.label z ≠ P.label y := fun e => hi ⟨y,hy,e.symm.trans hz⟩
  simpa only [hz,hxj,hyk] using
    (P.cross z x hzx).symm.trans ((hS z hzS x hx y hy).trans (P.cross z y hzy))

/-- In a prime quotient, no (proper) module of the ambient relation can
    cross more than one part. This includes non-induced copies. -/
theorem module_one_fibre {A : V → V → Prop} {Q : I → I → Prop}
    (P : Partition A Q) (hp : IsPrime Q) (hm : MixedIncidence Q)
    {S : Set V} (hS : IsModule A S) (hproper : ∃ z, z ∉ S) :
    (P.label '' S).Subsingleton := by
  rcases hp _ (image_module P hS) with h | h
  · exact h
  obtain ⟨z,hz⟩ := hproper
  obtain ⟨j,k,hj,hk,hout,hin⟩ := hm (P.label z)
  have hjS : j ∈ P.label '' S := by rw [h]; trivial
  have hkS : k ∈ P.label '' S := by rw [h]; trivial
  obtain ⟨x,hx,hxj⟩ := hjS
  obtain ⟨y,hy,hyk⟩ := hkS
  have hzx : P.label z ≠ P.label x := by rwa [hxj]
  have hzy : P.label z ≠ P.label y := by rwa [hyk]
  have ax : A z x := (P.cross z x hzx).mpr (by rwa [hxj])
  have ay : ¬ A z y := fun h' => hin (by simpa only [hyk] using (P.cross z y hzy).mp h')
  exact (ay ((hS z hz x hx y hy).mp ax)).elim

theorem fibre_module {A : V → V → Prop} {Q : I → I → Prop}
    (R : Partition A Q) (i : I) : IsModule A {v | R.label v = i} := by
  intro z hz x hx y hy
  change R.label z ≠ i at hz
  change R.label x = i at hx
  change R.label y = i at hy
  have hzx : R.label z ≠ R.label x := by rwa [hx]
  have hzy : R.label z ≠ R.label y := by rwa [hy]
  have e : R.label x = R.label y := hx.trans hy.symm
  exact (R.cross z x hzx).trans ((by rw [e] : Q (R.label z) (R.label x) ↔
    Q (R.label z) (R.label y)).trans (R.cross z y hzy).symm)

/-- Uniqueness of the classes as subsets, without any absent-edge
    assumption inside a class. -/
theorem partition_rigid {A : V → V → Prop} {Q : I → I → Prop}
    (P R : Partition A Q) (hp : IsPrime Q) (hm : MixedIncidence Q)
    {x y : V} : P.label x = P.label y ↔ R.label x = R.label y := by
  have oneWay (P R : Partition A Q) (h : R.label x = R.label y) :
      P.label x = P.label y := by
    obtain ⟨j,k,hj,hk,ho,hi⟩ := hm (R.label x)
    obtain ⟨z,hz⟩ := R.onto j
    have hproper : ∃ z, z ∉ ({v | R.label v = R.label x} : Set V) :=
      ⟨z,fun hz' => hj (hz'.symm.trans hz)⟩
    exact (module_one_fibre P hp hm (fibre_module R _) hproper)
      (show P.label x ∈ P.label '' {v | R.label v = R.label x} from ⟨x,rfl,rfl⟩)
      (show P.label y ∈ P.label '' {v | R.label v = R.label x} from ⟨y,h.symm,rfl⟩)
  exact ⟨oneWay R P,oneWay P R⟩

end OrientedBlowup



namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def Adj (A : V → V → Prop) (x y : V) := A x y ∨ A y x

def Complete (Q : I → I → Prop) : Prop :=
  ∀ x y, x ≠ y → Q x y ∨ Q y x

structure Copy (A : V → V → Prop) (Q : I → I → Prop) (s : ℕ) where
  part : I → Finset V
  size : ∀ i, (part i).card = s
  disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  cross : ∀ i j, i ≠ j → ∀ x ∈ part i, ∀ y ∈ part j, (A x y ↔ Q i j)

variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

def Copy.carrier (C : Copy A Q s) : Finset V := Finset.univ.biUnion C.part

omit [Fintype V] [DecidableEq I] in
theorem Copy.mem_carrier (C : Copy A Q s) {x : V} :
   x ∈ C.carrier ↔ ∃ i, x ∈ C.part i := by
  simp [Copy.carrier]

omit [Fintype V] [DecidableEq I] in
theorem Copy.carrier_size (C : Copy A Q s) : C.carrier.card = Fintype.card I * s := by
  unfold Copy.carrier
  rw [Finset.card_biUnion]
  · simp [C.size]
  · intro i hi j hj hij
    exact C.disjoint i j hij

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem Copy.unique_part (C : Copy A Q s) {i j : I} {x : V}
    (hi : x ∈ C.part i) (hj : x ∈ C.part j) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (C.disjoint i j hn) hi hj

def Copy.SamePart (C : Copy A Q s) (x y : V) : Prop :=
  ∃ i, x ∈ C.part i ∧ y ∈ C.part i

private noncomputable def Copy.indexOn (C : Copy A Q s) (S : Finset V)
    (hS : S ⊆ C.carrier) (x : ↥S) : I :=
  Classical.choose (C.mem_carrier.mp (hS x.2))

omit [Fintype V] [DecidableEq I] in
private theorem Copy.indexOn_mem (C : Copy A Q s) {S : Finset V}
    (hS : S ⊆ C.carrier) (x : ↥S) : x.1 ∈ C.part (C.indexOn S hS x) :=
  Classical.choose_spec (C.mem_carrier.mp (hS x.2))

private noncomputable def Copy.on (C : Copy A Q s) (S : Finset V)
    (hS : S ⊆ C.carrier) (hpart : ∀ i, ∃ x ∈ S, x ∈ C.part i) :
    Partition (fun x y : ↥S => A x.1 y.1) Q where
  label := C.indexOn S hS
  onto i := by
    obtain ⟨x,hx,hxi⟩ := hpart i
    exact ⟨⟨x,hx⟩, C.unique_part (C.indexOn_mem hS ⟨x,hx⟩) hxi⟩
  cross x y hne := C.cross _ _ hne _ (C.indexOn_mem hS x) _ (C.indexOn_mem hS y)

omit [Fintype V] in
private theorem Copy.on_label_eq (C : Copy A Q s) {S : Finset V}
    (hS : S ⊆ C.carrier) (hpart : ∀ i, ∃ x ∈ S, x ∈ C.part i) (x y : ↥S) :
    (C.on S hS hpart).label x = (C.on S hS hpart).label y ↔ C.SamePart x.1 y.1 := by
  constructor
  · intro h
    change C.indexOn S hS x = C.indexOn S hS y at h
    exact ⟨_, C.indexOn_mem hS x, h.symm ▸ C.indexOn_mem hS y⟩
  · rintro ⟨i,hxi,hyi⟩
    exact (C.unique_part (C.indexOn_mem hS x) hxi).trans
      (C.unique_part (C.indexOn_mem hS y) hyi).symm

omit [DecidableEq I] in
theorem Copy.overlap_each (C D : Copy A Q s)
    (hsmall : Fintype.card V - Fintype.card I * s < s) :
    ∀ i, ∃ x ∈ C.carrier ∩ D.carrier, x ∈ C.part i := by
  intro i
  by_contra h
  have sub : C.part i ⊆ D.carrierᶜ := by
    intro x hx
    apply Finset.mem_compl.mpr
    intro hxD
    exact h ⟨x,Finset.mem_inter.mpr ⟨C.mem_carrier.mpr ⟨i,hx⟩,hxD⟩,hx⟩
  have hc := Finset.card_le_card sub
  rw [C.size i,Finset.card_compl,D.carrier_size] at hc
  omega

theorem Copy.overlap_rigid (C D : Copy A Q s)
    (hp : IsPrime Q) (hm : MixedIncidence Q)
    (hsmall : Fintype.card V - Fintype.card I * s < s)
    {x y : V} (hxC : x ∈ C.carrier) (hxD : x ∈ D.carrier)
              (hyC : y ∈ C.carrier) (hyD : y ∈ D.carrier) :
    C.SamePart x y ↔ D.SamePart x y := by
  let S := C.carrier ∩ D.carrier
  let x' : ↥S := ⟨x,Finset.mem_inter.mpr ⟨hxC,hxD⟩⟩
  let y' : ↥S := ⟨y,Finset.mem_inter.mpr ⟨hyC,hyD⟩⟩
  have hC : ∀ i, ∃ a ∈ S, a ∈ C.part i := C.overlap_each D hsmall
  have hD : ∀ i, ∃ a ∈ S, a ∈ D.part i := by
    simpa [S,Finset.inter_comm] using D.overlap_each C hsmall
  let P := C.on S Finset.inter_subset_left hC
  let R := D.on S Finset.inter_subset_right hD
  have hh : P.label x' = P.label y' ↔ R.label x' = R.label y' := partition_rigid P R hp hm
  exact (C.on_label_eq _ hC x' y').symm.trans (hh.trans (D.on_label_eq _ hD x' y'))

/-- Exactly the two consequences of saturation involving isolated vertices
    and disjointness of the already-present edge, on the active vertex type. -/
structure CoreRules (A : V → V → Prop) (Q : I → I → Prop) (s : ℕ) : Prop where
  outside : ∀ C : Copy A Q s, ∀ x, x ∉ C.carrier → ∀ y, y ∉ C.carrier → ¬ Adj A x y
  avoid : ∀ x : V, ∃ C : Copy A Q s, x ∉ C.carrier
  active : ∀ x : V, ∃ y, Adj A x y

omit [Fintype V] [DecidableEq I] in
theorem Copy.kept_other_parts (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) {i j : I} (hij : i ≠ j)
    {b : V} (hb : b ∈ C.part i) (hd : b ∉ D.carrier) : C.part j ⊆ D.carrier := by
  intro y hy
  by_contra hn
  apply h.outside D b hd y hn
  rcases hQ i j hij with hq | hq
  · exact Or.inl ((C.cross i j hij b hb y hy).mpr hq)
  · exact Or.inr ((C.cross j i hij.symm y hy b hb).mpr hq)

theorem Copy.replaces (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hp : IsPrime Q) (hm : MixedIncidence Q)
    (hsmall : Fintype.card V - Fintype.card I * s < s)
    {i : I} {b w a : V} (hb : b ∈ C.part i) (hd : b ∉ D.carrier)
    (hwC : w ∉ C.carrier) (hwD : w ∈ D.carrier)
    (haC : a ∈ C.part i) (haD : a ∈ D.carrier) :
    D.SamePart w a := by
  obtain ⟨k,hk⟩ := D.mem_carrier.mp hwD
  obtain ⟨v,hv,hvk⟩ := D.overlap_each C hsmall k
  obtain ⟨j,hvj⟩ := C.mem_carrier.mp (Finset.mem_inter.mp hv).2
  have eq : i = j := by
    by_contra hn
    have sub : C.part j ⊆ D.part k := by
      intro u hu
      have huD := C.kept_other_parts D h hQ hn hb hd hu
      have eq := (C.overlap_rigid D hp hm hsmall
        (C.mem_carrier.mpr ⟨j,hu⟩) huD (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1).mp
          ⟨j,hu,hvj⟩
      obtain ⟨l,hul,hvl⟩ := eq
      rwa [D.unique_part hvl hvk] at hul
    have eq1 : C.part j = D.part k :=
      Finset.eq_of_subset_of_card_le sub (by rw [C.size j,D.size k])
    exact hwC (C.mem_carrier.mpr ⟨j,eq1.symm ▸ hk⟩)
  have eql := (C.overlap_rigid D hp hm hsmall
    (C.mem_carrier.mpr ⟨i,haC⟩) haD (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1).mp
      ⟨i,haC,eq.symm ▸ hvj⟩
  obtain ⟨l,hal,hvl⟩ := eql
  exact ⟨k,hk,D.unique_part hvl hvk ▸ hal⟩

/-- The extra active set cannot be smaller than one entire equal part. -/
theorem core_lower (C : Copy A Q s) (h : CoreRules A Q s)
    (hI : Nonempty I) (hQ : Complete Q) (hp : IsPrime Q) (hm : MixedIncidence Q) (hs : 0 < s) :
    s ≤ Fintype.card V - Fintype.card I * s := by
  classical
  by_contra hn
  have hsmall : Fintype.card V - Fintype.card I * s < s := by omega
  have hw : ∃ w : V, w ∉ C.carrier := by
    obtain ⟨i⟩ := hI
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa [C.size i] using hs : 0 < (C.part i).card)
    obtain ⟨D,hd⟩ := h.avoid x
    by_contra hw
    have hC : C.carrier = Finset.univ := by
      apply Finset.eq_univ_of_forall
      exact fun z => not_not.mp (fun h => hw ⟨z,h⟩)
    have hD : D.carrier = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [← hC,C.carrier_size,D.carrier_size]
    exact hd (by simp [hD])
  obtain ⟨w,hwC⟩ := hw
  obtain ⟨b₀,hwb⟩ := h.active w
  have hb₀ : b₀ ∈ C.carrier := by
    by_contra e
    exact h.outside C w hwC b₀ e hwb
  obtain ⟨D,hd⟩ := h.avoid b₀
  have hwD : w ∈ D.carrier := by
    by_contra e
    exact h.outside D w e b₀ hd hwb
  obtain ⟨i,hwi⟩ := D.mem_carrier.mp hwD
  obtain ⟨j,k,hij,hik,ho,hi⟩ := hm i
  have hjk : j ≠ k := fun he => hi (he ▸ ho)
  obtain ⟨b,hb,hbj⟩ := D.overlap_each C hsmall j
  obtain ⟨c,hc,hck⟩ := D.overlap_each C hsmall k
  have hbC := (Finset.mem_inter.mp hb).2
  have hcC := (Finset.mem_inter.mp hc).2
  have hbD := (Finset.mem_inter.mp hb).1
  have hcD := (Finset.mem_inter.mp hc).1
  have hwb' : Adj A w b := Or.inl ((D.cross i j hij w hwi b hbj).mpr ho)
  have hwc' : Adj A w c := by
    rcases hQ i k hik with hq | hq
    · exact (hi hq).elim
    · exact Or.inr ((D.cross k i hik.symm c hck w hwi).mpr hq)
  obtain ⟨u,hbu⟩ := C.mem_carrier.mp hbC
  obtain ⟨v,hcv⟩ := C.mem_carrier.mp hcC
  have huv : u ≠ v := by
    intro e
    have hh := (C.overlap_rigid D hp hm hsmall hbC hbD hcC hcD).mp
      ⟨u,hbu,e.symm ▸ hcv⟩
    obtain ⟨l,hbl,hcl⟩ := hh
    exact hjk ((D.unique_part hbj hbl).trans (D.unique_part hck hcl).symm)
  obtain ⟨B,hB⟩ := h.avoid b
  obtain ⟨E,hE⟩ := h.avoid c
  have hwB : w ∈ B.carrier := by
    by_contra e
    exact h.outside B w e b hB hwb'
  have hwE : w ∈ E.carrier := by
    by_contra e
    exact h.outside E w e c hE hwc'
  obtain ⟨a,ha,hau⟩ := C.overlap_each B hsmall u
  obtain ⟨d,hdr,hdv⟩ := C.overlap_each E hsmall v
  have haC := (Finset.mem_inter.mp ha).1
  have haB := (Finset.mem_inter.mp ha).2
  have hdC := (Finset.mem_inter.mp hdr).1
  have hdE := (Finset.mem_inter.mp hdr).2
  have haE := C.kept_other_parts E h hQ huv.symm hcv hE hau
  have hwaB := C.replaces B h hQ hp hm hsmall hbu hB hwC hwB hau haB
  have hwdE := C.replaces E h hQ hp hm hsmall hcv hE hwC hwE hdv hdE
  have hwaE := (B.overlap_rigid E hp hm hsmall hwB hwE haB haE).mp hwaB
  obtain ⟨l,hwl,hal⟩ := hwaE
  obtain ⟨k,hwk,hdk⟩ := hwdE
  have hll : l = k := E.unique_part hwl hwk
  obtain ⟨z,haz,hdz⟩ := (C.overlap_rigid E hp hm hsmall haC haE hdC hdE).mpr
    ⟨k,hll ▸ hal,hdk⟩
  exact huv ((C.unique_part hau haz).trans (C.unique_part hdv hdz).symm)

end OrientedBlowup



namespace OrientedBlowup

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem Adj.symm {x y : V} (h : Adj A x y) : Adj A y x := Or.symm h

omit [Fintype V] [DecidableEq I] in
theorem Copy.part_subset (C : Copy A Q s) (i : I) : C.part i ⊆ C.carrier :=
  fun _ h => C.mem_carrier.mpr ⟨i,h⟩

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem Copy.adj_of_classes (C : Copy A Q s) (hQ : Complete Q)
    {i j : I} (hne : i ≠ j) {x y : V} (hx : x ∈ C.part i) (hy : y ∈ C.part j) :
    Adj A x y := by
  rcases hQ i j hne with h | h
  · exact Or.inl ((C.cross i j hne x hx y hy).mpr h)
  · exact Or.inr ((C.cross j i hne.symm y hy x hx).mpr h)

omit [Fintype V] [DecidableEq I] in
theorem CoreRules.in_copy (h : CoreRules A Q s) (x : V) :
    ∃ C : Copy A Q s, x ∈ C.carrier := by
  obtain ⟨b,hb⟩ := h.active x
  obtain ⟨D,hd⟩ := h.avoid b
  exact ⟨D,by by_contra hx; exact h.outside D x hx b hd hb⟩

/-- Count neighbors in a given finite set. -/
noncomputable def degIn (A : V → V → Prop) (S : Finset V) (x : V) : ℕ := by
  classical
  exact (S.filter (Adj A x)).card

omit [Fintype V] [DecidableEq I] in
theorem CoreRules.degree_in_carrier_lower (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) {x : V} (hx : x ∉ C.carrier) :
    Fintype.card I * s - s ≤ degIn A C.carrier x := by
  classical
  obtain ⟨D,hxD⟩ := h.in_copy x
  obtain ⟨i,hxi⟩ := D.mem_carrier.mp hxD
  have sub : D.carrier \ D.part i ⊆ C.carrier.filter (Adj A x) := by
    intro y hy
    obtain ⟨hyD,hyi⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨j,hyj⟩ := D.mem_carrier.mp hyD
    have hij : i ≠ j := by
      intro e
      exact hyi (e.symm ▸ hyj)
    have hadj := D.adj_of_classes hQ hij hxi hyj
    have hyC : y ∈ C.carrier := by
      by_contra hyC
      exact h.outside C x hx y hyC hadj
    exact Finset.mem_filter.mpr ⟨hyC,hadj⟩
  have hh := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (D.part_subset i),D.carrier_size,D.size] at hh
  exact hh

theorem CoreRules.degree_outside_upper (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (_hs : 0 < s) {x : V} (_hx : x ∈ C.carrier) :
    degIn A C.carrierᶜ x ≤ s := by
  classical
  obtain ⟨D,hxD⟩ := h.avoid x
  let W := C.carrierᶜ.filter (Adj A x)
  change W.card ≤ s
  by_cases hn : W.Nonempty
  · obtain ⟨w,hw⟩ := hn
    have inside {y : V} (hy : y ∈ W) : y ∈ D.carrier := by
      by_contra h'
      exact h.outside D x hxD y h' (Finset.mem_filter.mp hy).2
    obtain ⟨i,hwi⟩ := D.mem_carrier.mp (inside hw)
    have sub : W ⊆ D.part i := by
      intro y hy
      obtain ⟨j,hyj⟩ := D.mem_carrier.mp (inside hy)
      by_cases e : i = j
      · exact e.symm ▸ hyj
      · have na := h.outside C w (Finset.mem_compl.mp (Finset.mem_filter.mp hw).1)
          y (Finset.mem_compl.mp (Finset.mem_filter.mp hy).1)
        exact (na (D.adj_of_classes hQ e hwi hyj)).elim
    exact (Finset.card_le_card sub).trans (D.size i).le
  · have hh : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hh]

omit [Fintype V] [DecidableEq V] in
theorem sum_degIn_comm (A : V → V → Prop) (C W : Finset V) :
    ∑ w ∈ W, degIn A C w = ∑ x ∈ C, degIn A W x := by
  classical
  conv_lhs =>
    enter [2,w]
    unfold degIn
    rw [Finset.card_filter]
  conv_rhs =>
    enter [2,x]
    unfold degIn
    rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hx : Adj A x w
  · have hw : Adj A w x := hx.symm
    simp [hx,hw]
  · have hw : ¬ Adj A w x := fun h => hx h.symm
    simp [hx,hw]

theorem core_upper_product (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) :
    (Fintype.card V - Fintype.card I * s) * (Fintype.card I * s - s) ≤ Fintype.card I * s * s := by
  classical
  let W : Finset V := C.carrierᶜ
  have lo : ∑ w ∈ W, (Fintype.card I * s - s) ≤ ∑ w ∈ W, degIn A C.carrier w :=
    Finset.sum_le_sum (fun w hw => h.degree_in_carrier_lower C hQ (Finset.mem_compl.mp hw))
  have hi : ∑ x ∈ C.carrier, degIn A W x ≤ ∑ x ∈ C.carrier, s :=
    Finset.sum_le_sum (fun x hx => h.degree_outside_upper C hQ hs hx)
  rw [sum_degIn_comm] at lo
  have hh := lo.trans hi
  simp [Finset.card_compl,W,C.carrier_size] at hh
  exact hh

theorem core_upper (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 2 ≤ s) (hq : s+2 ≤ Fintype.card I) :
    Fintype.card V - Fintype.card I * s ≤ s := by
  have hprod := core_upper_product C h hQ (by omega)
  let q := Fintype.card I
  let t := Fintype.card V - q*s
  have hq' : s+2 ≤ q := hq
  have hp : t * (q*s-s) ≤ q*s*s := hprod
  have eq : q*s-s = (q-1)*s := by rw [Nat.sub_mul]; simp
  rw [eq,← Nat.mul_assoc,Nat.mul_right_comm q s s] at hp
  have hcancel := Nat.le_of_mul_le_mul_right hp (show 0<s by omega)
  by_contra hh
  change ¬ t ≤ s at hh
  have ht : s+1 ≤ t := by omega
  have hh' := Nat.mul_le_mul_right (q-1) ht
  have hlim : (s+1)*(q-1) ≤ q*s := hh'.trans hcancel
  have hslt : s < q-1 := by omega
  have hposq : 0 < q := by omega
  have hsx : s*(q-1)+s = s*q := by
    rw [← Nat.mul_succ]
    congr
    omega
  rw [Nat.add_mul,one_mul,mul_comm q s,← hsx] at hlim
  omega

end OrientedBlowup



namespace OrientedBlowup

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

noncomputable def nonNbr (A : V → V → Prop) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => ¬ Adj A x y)

omit [DecidableEq V] in
theorem mem_nonNbr {x y : V} : y ∈ nonNbr A x ↔ ¬ Adj A x y := by
  classical
  simp [nonNbr]

noncomputable def hood (A : V → V → Prop) (S : Finset V) : Finset V :=
  S.biUnion (nonNbr A)

theorem mem_hood {S : Finset V} {x : V} :
    x ∈ hood A S ↔ ∃ z ∈ S, ¬ Adj A z x := by
  simp [hood,mem_nonNbr]

def Cohesive (A : V → V → Prop) (Q : I → I → Prop) (s : ℕ) (S : Finset V) :=
  ∀ C : Copy A Q s, S ⊆ C.carrier → ∃ i, S ⊆ C.part i

omit [Fintype V] [DecidableEq I] in
theorem cohesive_single (x : V) : Cohesive A Q s {x} := by
  intro C hC
  obtain ⟨i,hi⟩ := C.mem_carrier.mp (hC (Finset.mem_singleton_self x))
  exact ⟨i,Finset.singleton_subset_iff.mpr hi⟩

omit [Fintype V] in
theorem cohesive_grow (hQ : Complete Q) {S : Finset V} (hS : Cohesive A Q s S)
    {w b : V} (hb : b ∈ S) (hn : ¬ Adj A b w) : Cohesive A Q s (insert w S) := by
  intro C hC
  obtain ⟨i,hi⟩ := hS C (fun z hz => hC (Finset.mem_insert_of_mem hz))
  have hwC := hC (Finset.mem_insert_self _ _)
  obtain ⟨j,hj⟩ := C.mem_carrier.mp hwC
  have eq : i = j := by
    by_contra ne
    exact hn (C.adj_of_classes hQ ne (hi hb) hj)
  refine ⟨i,?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact eq.symm ▸ hj
  · exact hi hv

omit [DecidableEq I] in
theorem CoreRules.nonNbr_upper (h : CoreRules A Q s) (hQ : Complete Q)
    (hsize : Fintype.card V = (Fintype.card I+1)*s) (x : V) :
    (nonNbr A x).card ≤ 2*s := by
  classical
  obtain ⟨C,hx⟩ := h.in_copy x
  obtain ⟨i,hxi⟩ := C.mem_carrier.mp hx
  have sub : C.carrier \ C.part i ⊆ (nonNbr A x)ᶜ := by
    intro w hw
    obtain ⟨hwC,hwi⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨j,hwj⟩ := C.mem_carrier.mp hwC
    have ne : i ≠ j := by
      intro e
      exact hwi (e.symm ▸ hwj)
    exact Finset.mem_compl.mpr (fun z => (mem_nonNbr.mp z) (C.adj_of_classes hQ ne hxi hwj))
  have hh := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (C.part_subset i),C.carrier_size,C.size,Finset.card_compl] at hh
  rw [hsize,Nat.add_mul,one_mul] at hh
  have hq : s ≤ Fintype.card I * s := calc
    s = (C.part i).card := (C.size i).symm
    _ ≤ C.carrier.card := Finset.card_le_card (C.part_subset i)
    _ = _ := C.carrier_size
  have hn := Finset.card_le_univ (nonNbr A x)
  rw [hsize,Nat.add_mul,one_mul] at hn
  omega

theorem hood_grow (hno : ∀ x, ¬ A x x) {S : Finset V} {w b : V}
    (hw : w ∉ S) (hb : b ∈ S) (hn : ¬ Adj A b w) :
    (hood A (insert w S)).card + 2 ≤ (hood A S).card + (nonNbr A w).card := by
  classical
  have nbself (x : V) : ¬ Adj A x x := fun h => h.elim (hno x) (hno x)
  have wNb : w ∈ hood A S := mem_hood.mpr ⟨b,hb,hn⟩
  have bNb : b ∈ hood A S := mem_hood.mpr ⟨b,hb,nbself b⟩
  have wb : w ≠ b := fun he => hw (he.symm ▸ hb)
  have sub : ({w,b} : Finset V) ⊆ nonNbr A w ∩ hood A S := by
    intro v hv
    rcases Finset.mem_insert.mp hv with he | hv
    · subst v
      exact Finset.mem_inter.mpr ⟨mem_nonNbr.mpr (nbself w),wNb⟩
    · have he := Finset.mem_singleton.mp hv
      subst v
      exact Finset.mem_inter.mpr ⟨mem_nonNbr.mpr (fun h => hn h.symm),bNb⟩
  have hi := Finset.card_le_card sub
  rw [show ({w,b} : Finset V).card = 2 from Finset.card_eq_two.mpr ⟨w,b,wb,rfl⟩] at hi
  change ((insert w S).biUnion (nonNbr A)).card + 2 ≤ _
  rw [Finset.biUnion_insert]
  change (nonNbr A w ∪ hood A S).card + 2 ≤ _
  have hu := Finset.card_union_add_card_inter (nonNbr A w) (hood A S)
  omega

omit [DecidableEq I] in
theorem CoreRules.cohesive_large (h : CoreRules A Q s) {S : Finset V}
    (hc : Cohesive A Q s S) (hs : s < S.card) : hood A S = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro w
  obtain ⟨C,hwC⟩ := h.avoid w
  have hsub : ¬ S ⊆ C.carrier := by
    intro sub
    obtain ⟨i,hi⟩ := hc C sub
    have hs' := Finset.card_le_card hi
    rw [C.size] at hs'
    omega
  by_contra hn
  apply hsub
  intro z hz
  by_contra hzC
  exact hn (mem_hood.mpr ⟨z,hz,h.outside C z hzC w hwC⟩)

/-- The missing-adjacency graph of a saturated active core is the
    disjoint union of cliques of size s, stated as literal neighborhoods. -/
theorem core_blocks (h : CoreRules A Q s) (hQ : Complete Q) (hno : ∀ x, ¬ A x x)
    (hsize : Fintype.card V = (Fintype.card I+1)*s)
    (hq : s+2 ≤ Fintype.card I) (hs : 2 ≤ s) (x : V) :
    ∃ S : Finset V, x ∈ S ∧ S.card = s ∧ ∀ z ∈ S, nonNbr A z = S := by
  classical
  obtain ⟨C,hx⟩ := h.avoid x
  let S := C.carrierᶜ
  have hxS : x ∈ S := Finset.mem_compl.mpr hx
  have hsS : S.card = s := by
    change C.carrierᶜ.card = s
    rw [Finset.card_compl,C.carrier_size,hsize,Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
  have noAdjS (z w : V) (hz : z ∈ S) (hw : w ∈ S) : ¬ Adj A z w :=
    h.outside C z (Finset.mem_compl.mp hz) w (Finset.mem_compl.mp hw)
  have hc : Cohesive A Q s S := by
    intro D hD
    obtain ⟨i,hi⟩ := D.mem_carrier.mp (hD hxS)
    refine ⟨i, ?_⟩
    intro w hw
    obtain ⟨j,hj⟩ := D.mem_carrier.mp (hD hw)
    by_cases ne : i = j
    · exact ne.symm ▸ hj
    · exact ((noAdjS x w hxS hw) (D.adj_of_classes hQ ne hi hj)).elim
  have bound : (hood A S).card ≤ s+s*s := by
    let T := S.biUnion (fun v => nonNbr A v \ S)
    have inc : hood A S ⊆ S ∪ T := by
      intro w hw
      obtain ⟨v,hv,hn⟩ := mem_hood.mp hw
      by_cases hwS : w ∈ S
      · exact Finset.mem_union.mpr (Or.inl hwS)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨v,hv,Finset.mem_sdiff.mpr ⟨mem_nonNbr.mpr hn,hwS⟩⟩))
    have hh : T.card ≤ ∑ v ∈ S, (nonNbr A v \ S).card := Finset.card_biUnion_le
    have hu : ∑ v ∈ S, (nonNbr A v \ S).card ≤ ∑ v ∈ S, s := by
      apply Finset.sum_le_sum
      intro v hv
      have sub : S ⊆ nonNbr A v := fun w hw => mem_nonNbr.mpr (noAdjS v w hv hw)
      have hd := h.nonNbr_upper hQ hsize v
      rw [Finset.card_sdiff_of_subset sub,hsS]
      omega
    have tt := hh.trans hu
    simp [hsS] at tt
    exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans (by omega))
  have closed : hood A S ⊆ S := by
    intro w hw
    by_contra hn
    obtain ⟨b,hb,hbw⟩ := mem_hood.mp hw
    have large : s < (insert w S).card := by rw [Finset.card_insert_of_notMem hn,hsS]; omega
    have cover := h.cohesive_large (cohesive_grow hQ hc hb hbw) large
    have step := hood_grow hno hn hb hbw
    rw [cover,Finset.card_univ,hsize] at step
    have non := h.nonNbr_upper hQ hsize w
    have hq' : (s+2+1)*s ≤ (Fintype.card I+1)*s :=
      Nat.mul_le_mul_right s (by omega)
    rw [Nat.add_mul,Nat.add_mul,one_mul] at hq'
    omega
  refine ⟨S,hxS,hsS,?_⟩
  intro z hz
  apply Finset.Subset.antisymm
  · intro w hw
    exact closed (mem_hood.mpr ⟨z,hz,mem_nonNbr.mp hw⟩)
  · intro w hw
    exact mem_nonNbr.mpr (noAdjS z w hz hw)

end OrientedBlowup



namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

def Oriented (A : V → V → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ ∀ x y, A x y → ¬ A y x

def Tournament (Q : I → I → Prop) : Prop :=
  Oriented Q ∧ Complete Q

noncomputable def classSets (A : V → V → Prop) : Finset (Finset V) :=
  Finset.univ.image (nonNbr A)

abbrev Classes (A : V → V → Prop) := ↥(classSets A)

noncomputable def classOf (A : V → V → Prop) (x : V) : Classes A :=
  ⟨nonNbr A x, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩

noncomputable def rep (A : V → V → Prop) (j : Classes A) : V :=
  Classical.choose (Finset.mem_image.mp j.2)

theorem rep_eq (A : V → V → Prop) (j : Classes A) :
    nonNbr A (rep A j) = j.1 :=
  (Classical.choose_spec (Finset.mem_image.mp j.2)).2

omit [DecidableEq V] in
theorem self_mem_nonNbr (hno : ∀ x, ¬ A x x) (x : V) : x ∈ nonNbr A x :=
  mem_nonNbr.mpr (fun h => h.elim (hno x) (hno x))

def Blocks (A : V → V → Prop) (s : ℕ) : Prop :=
  ∀ x : V, ∃ S : Finset V, x ∈ S ∧ S.card = s ∧ ∀ z ∈ S, nonNbr A z = S

omit [DecidableEq V] in
theorem blocks_size (h : Blocks A s) (x : V) : (nonNbr A x).card = s := by
  obtain ⟨S,hx,hs,hS⟩ := h x
  rwa [hS x hx]

theorem blocks_eq (h : Blocks A s) (hno : ∀ x, ¬ A x x) {x y : V} :
    classOf A x = classOf A y ↔ ¬ Adj A x y := by
  constructor
  · intro e
    have e' : nonNbr A x = nonNbr A y := congrArg Subtype.val e
    apply mem_nonNbr.mp
    rw [e']
    exact self_mem_nonNbr hno y
  · intro hn
    obtain ⟨S,hx,hs,hS⟩ := h x
    have hy : y ∈ S := by rw [← hS x hx]; exact mem_nonNbr.mpr hn
    exact Subtype.ext ((hS x hx).trans (hS y hy).symm)

theorem belongs_class (h : Blocks A s) (hno : ∀ x, ¬ A x x) {x : V} {j : Classes A} :
    x ∈ j.1 ↔ classOf A x = j := by
  rw [← rep_eq A j,mem_nonNbr]
  have e : classOf A (rep A j) = j := Subtype.ext (rep_eq A j)
  exact ⟨fun h' => ((blocks_eq h hno).mpr (fun z => h' z.symm)).trans e,
    fun h' z => (blocks_eq h hno).mp (h'.trans e.symm) z.symm⟩

theorem class_size (h : Blocks A s) (j : Classes A) : j.1.card = s := by
  rw [← rep_eq A j]
  exact blocks_size h (rep A j)

theorem class_card (h : Blocks A s) (hno : ∀ x, ¬ A x x) (_hs : 0 < s) :
    Fintype.card V = Fintype.card (Classes A)*s := by
  classical
  have union : (classSets A).biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact Finset.mem_biUnion.mpr ⟨nonNbr A x,(classOf A x).2,self_mem_nonNbr hno x⟩
  have dis : (classSets A : Set (Finset V)).PairwiseDisjoint id := by
    intro C hC D hD hne
    change Disjoint C D
    rw [Finset.disjoint_left]
    intro x hx hy
    have eq₁ := (belongs_class h hno (j := ⟨C,hC⟩)).mp hx
    have eq₂ := (belongs_class h hno (j := ⟨D,hD⟩)).mp hy
    exact hne (congrArg Subtype.val (eq₁.symm.trans eq₂))
  rw [← Finset.card_univ,← union,Finset.card_biUnion dis, Fintype.card_coe]
  exact (Finset.sum_congr rfl (fun k hk => class_size h ⟨k,hk⟩)).trans (by simp)

omit [DecidableEq I] in
theorem class_delete_copy (h : CoreRules A Q s) (hb : Blocks A s)
    (hsize : Fintype.card V = (Fintype.card I+1)*s)
    (j : Classes A) : ∃ C : Copy A Q s, C.carrier = j.1ᶜ := by
  obtain ⟨C,hC⟩ := h.avoid (rep A j)
  have incl : C.carrierᶜ ⊆ j.1 := by
    intro x hx
    rw [← rep_eq A j]
    exact mem_nonNbr.mpr (h.outside C (rep A j) hC x (Finset.mem_compl.mp hx))
  have eq : C.carrierᶜ = j.1 := Finset.eq_of_subset_of_card_le incl (by
    rw [class_size hb j,Finset.card_compl,C.carrier_size,hsize,Nat.add_mul,one_mul]
    omega)
  exact ⟨C,by rw [← eq,compl_compl]⟩

theorem part_eq_class (hQ : Complete Q) (hb : Blocks A s) (hno : ∀ x, ¬ A x x)
    {j : Classes A} (C : Copy A Q s) (hc : C.carrier = j.1ᶜ)
    {i : I} {x : V} (hx : x ∈ C.part i) : C.part i = nonNbr A x := by
  have hc' : x ∈ C.carrier := C.part_subset i hx
  have hn : x ∉ j.1 := Finset.mem_compl.mp (hc ▸ hc')
  have sub : nonNbr A x ⊆ C.part i := by
    intro y hy
    have eq := (blocks_eq hb hno).mpr (mem_nonNbr.mp hy)
    have hy' : y ∉ j.1 :=
      fun h => hn ((belongs_class hb hno).mpr (eq.trans ((belongs_class hb hno).mp h)))
    have hyC : y ∈ C.carrier := by rw [hc]; exact Finset.mem_compl.mpr hy'
    obtain ⟨k,hyk⟩ := C.mem_carrier.mp hyC
    by_cases ne : i = k
    · exact ne.symm ▸ hyk
    · exact ((mem_nonNbr.mp hy) (C.adj_of_classes hQ ne hx hyk)).elim
  exact (Finset.eq_of_subset_of_card_le sub (by rw [blocks_size hb x,C.size i])).symm

/-- Order q+1, directed arcs induced uniformly between actual independent
    classes of the active host. -/
noncomputable def quotientArc (A : V → V → Prop) : Classes A → Classes A → Prop :=
  fun i j => A (rep A i) (rep A j)

theorem quotient_uniform (h : CoreRules A Q s) (hQ : Complete Q)
    (hb : Blocks A s) (hno : ∀ x, ¬ A x x)
    (hsize : Fintype.card V = (Fintype.card I+1)*s)
    (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    {x y : V} : A x y ↔ quotientArc A (classOf A x) (classOf A y) := by
  classical
  let i := classOf A x
  let j := classOf A y
  have cc := class_card hb hno (show 0<s by omega)
  have hcJ : Fintype.card (Classes A) = Fintype.card I+1 := by
    rw [hsize] at cc
    exact (Nat.eq_of_mul_eq_mul_right (show 0<s by omega) cc).symm
  by_cases eq : i = j
  · have hn := (blocks_eq hb hno).mp eq
    have hr : ¬ A (rep A i) (rep A j) := by simpa [eq] using hno (rep A j)
    exact ⟨fun h => (hn (Or.inl h)).elim,fun h => (hr h).elim⟩
  have spare : ∃ k : Classes A, k ≠ i ∧ k ≠ j := by
    by_contra hn
    have sub : (Finset.univ : Finset (Classes A)) ⊆ {i,j} := by
      intro k _
      by_contra e
      exact hn ⟨k,fun h => e (by simp [h]),fun h => e (by simp [h])⟩
    have hh := Finset.card_le_card sub
    rw [Finset.card_univ,hcJ,show ({i,j} : Finset (Classes A)).card = 2 from
      Finset.card_eq_two.mpr ⟨i,j,eq,rfl⟩] at hh
    omega
  obtain ⟨k,hki,hkj⟩ := spare
  obtain ⟨C,hC⟩ := class_delete_copy h hb hsize k
  have inCopy {z : V} (hz : classOf A z ≠ k) : z ∈ C.carrier := by
    rw [hC,Finset.mem_compl]
    exact fun h => hz ((belongs_class hb hno).mp h)
  have hxi : x ∈ C.carrier := inCopy hki.symm
  have hyj : y ∈ C.carrier := inCopy hkj.symm
  obtain ⟨a,hxa⟩ := C.mem_carrier.mp hxi
  obtain ⟨b,hyb⟩ := C.mem_carrier.mp hyj
  have eka : C.part a = i.1 := part_eq_class hQ hb hno C hC hxa
  have ekb : C.part b = j.1 := part_eq_class hQ hb hno C hC hyb
  have ab : a ≠ b := fun h' => eq (Subtype.ext (eka.symm.trans (h'.symm ▸ ekb)))
  have ra : rep A i ∈ C.part a := by rw [eka,← rep_eq A i]; exact self_mem_nonNbr hno _
  have rb : rep A j ∈ C.part b := by rw [ekb,← rep_eq A j]; exact self_mem_nonNbr hno _
  exact (C.cross a b ab x hxa y hyb).trans (C.cross a b ab _ ra _ rb).symm

end OrientedBlowup



namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

theorem prime_mixed (hp : IsPrime Q) (h3 : 3 ≤ Fintype.card I) : MixedIncidence Q := by
  classical
  intro i
  have two : ∃ j k : I, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    have hc : 1 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      omega
    obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp hc
    exact ⟨j,k,(Finset.mem_erase.mp hj).1,(Finset.mem_erase.mp hk).1,hjk⟩
  have notModule : ¬ IsModule Q {j | j ≠ i} := by
    intro hm
    rcases hp _ hm with h | h
    · obtain ⟨j,k,hj,hk,hjk⟩ := two
      exact hjk (h hj hk)
    · have hmem : i ∈ ({j | j ≠ i} : Set I) := by rw [h]; trivial
      exact hmem rfl
  have out : ∃ j, i ≠ j ∧ Q i j := by
    by_contra hn
    apply notModule
    intro z hz x hx y hy
    change x ≠ i at hx
    change y ≠ i at hy
    have e : z = i := by
      by_contra h'
      exact hz h'
    subst z
    exact ⟨fun h => (hn ⟨x,hx.symm,h⟩).elim,fun h => (hn ⟨y,hy.symm,h⟩).elim⟩
  have inn : ∃ k, i ≠ k ∧ ¬ Q i k := by
    by_contra hn
    apply notModule
    intro z hz x hx y hy
    change x ≠ i at hx
    change y ≠ i at hy
    have e : z = i := by
      by_contra h'
      exact hz h'
    subst z
    exact ⟨fun _ => not_not.mp (fun h => hn ⟨y,hy.symm,h⟩),
      fun _ => not_not.mp (fun h => hn ⟨x,hx.symm,h⟩)⟩
  obtain ⟨j,hj,hout⟩ := out
  obtain ⟨k,hk,hinn⟩ := inn
  exact ⟨j,k,hj,hk,hout,hinn⟩

/-- All vertex-deleted cards of R, on the given finite vertex type,
    are isomorphic to Q. -/
def CommonCard {J : Type*} (R : J → J → Prop) (Q : I → I → Prop) : Prop :=
  ∀ j : J, ∃ e : I ≃ {k : J // k ≠ j},
    ∀ x y, Q x y ↔ R (e x).1 (e y).1

theorem quotient_tournament (h : Oriented A) (hb : Blocks A s) :
    Tournament (quotientArc A) := by
  refine ⟨⟨fun x => h.1 _,fun x y h' => h.2 _ _ h'⟩,?_⟩
  intro x y ne
  by_contra hn
  have eq := (blocks_eq hb h.1).mpr
    (show ¬ Adj A (rep A x) (rep A y) from hn)
  exact ne ((Subtype.ext (rep_eq A x)).symm.trans (eq.trans (Subtype.ext (rep_eq A y))))

theorem quotient_card (h : CoreRules A Q s) (hQ : Complete Q)
    (hQno : ∀ i, ¬ Q i i) (hb : Blocks A s) (hno : ∀ x, ¬ A x x)
    (hsize : Fintype.card V = (Fintype.card I+1)*s)
    (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I) :
    CommonCard (quotientArc A) Q := by
  classical
  intro j
  obtain ⟨C,hC⟩ := class_delete_copy h hb hsize j
  have choosePart (i : I) : ∃ x, x ∈ C.part i := by
    exact Finset.card_pos.mp (by rw [C.size i]; omega)
  let pick : I → V := fun i => Classical.choose (choosePart i)
  have pick_mem (i : I) : pick i ∈ C.part i := Classical.choose_spec (choosePart i)
  have pick_not (i : I) : classOf A (pick i) ≠ j := by
    have hp := C.part_subset i (pick_mem i)
    rw [hC,Finset.mem_compl] at hp
    intro e
    exact hp ((belongs_class hb hno).mpr e)
  let f : I → {k : Classes A // k ≠ j} := fun i => ⟨classOf A (pick i),pick_not i⟩
  have hpart (i : I) : C.part i = nonNbr A (pick i) :=
    part_eq_class hQ hb hno C hC (pick_mem i)
  have hf : Function.Bijective f := by
    constructor
    · intro a b eq
      by_contra ne
      have ee : classOf A (pick a) = classOf A (pick b) := congrArg Subtype.val eq
      exact ((blocks_eq hb hno).mp ee) (C.adj_of_classes hQ ne (pick_mem a) (pick_mem b))
    · intro k
      have hk : rep A k.1 ∉ j.1 := by
        intro h'
        have e₁ : classOf A (rep A k.1) = k.1 := Subtype.ext (rep_eq A k.1)
        exact k.2 (e₁.symm.trans ((belongs_class hb hno).mp h'))
      have hx : rep A k.1 ∈ C.carrier := by rw [hC,Finset.mem_compl]; exact hk
      obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
      have e₁ : rep A k.1 ∈ nonNbr A (pick i) := (hpart i) ▸ hi
      have ee := (blocks_eq hb hno).mpr (mem_nonNbr.mp e₁)
      exact ⟨i,Subtype.ext (ee.trans (Subtype.ext (rep_eq A k.1)))⟩
  let e := Equiv.ofBijective f hf
  refine ⟨e,?_⟩
  intro a b
  change Q a b ↔ quotientArc A (classOf A (pick a)) (classOf A (pick b))
  by_cases ne : a = b
  · subst b
    exact ⟨fun h => (hQno a h).elim,fun h => (hno _ h).elim⟩
  · exact (C.cross a b ne _ (pick_mem a) _ (pick_mem b)).symm.trans
      (quotient_uniform h hQ hb hno hsize hs hq)

theorem core_classification (C : Copy A Q s) (h : CoreRules A Q s)
    (hA : Oriented A) (hQ : Tournament Q) (hp : IsPrime Q)
    (hs : 2 ≤ s) (hq : s+2 ≤ Fintype.card I) :
    Fintype.card V = (Fintype.card I+1)*s ∧ Tournament (quotientArc A) ∧
      CommonCard (quotientArc A) Q ∧
      (∀ j : Classes A, j.1.card = s) ∧
      ∀ x y, A x y ↔ quotientArc A (classOf A x) (classOf A y) := by
  have h3 : 3 ≤ Fintype.card I := by omega
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hm := prime_mixed hp h3
  have hlo := core_lower C h hI hQ.2 hp hm (show 0<s by omega)
  have hhi := core_upper C h hQ.2 hs hq
  have hv : Fintype.card I*s ≤ Fintype.card V := by
    rw [← C.carrier_size]
    exact Finset.card_le_univ _
  have hn : Fintype.card V = (Fintype.card I+1)*s := by
    rw [Nat.add_mul,one_mul]
    omega
  have hb : Blocks A s := core_blocks h hQ.2 hA.1 hn hq hs
  exact ⟨hn,quotient_tournament hA hb,quotient_card h hQ.2 hQ.1.1 hb hA.1 hn hs h3,
    class_size hb,fun x y => quotient_uniform h hQ.2 hb hA.1 hn hs h3⟩

end OrientedBlowup
