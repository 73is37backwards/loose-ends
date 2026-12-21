module

public import problems.prime_tournament_blowup_saturation.lean.core
public import problems.prime_tournament_blowup_saturation.lean.global_core

/-! Literal oriented saturation and eventual arc counts for the blow-up family. -/

@[expose] public section

namespace OrientedBlowup

variable {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {B : W → W → Prop} {Q : I → I → Prop} {s : ℕ}

def Copy.map (C : Copy A Q s) (e : V ↪ W) (he : ∀ x y, A x y ↔ B (e x) (e y)) :
    Copy B Q s where
  part i := (C.part i).map e
  size i := by rw [Finset.card_map,C.size]
  disjoint i j hn := by
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hxi
    obtain ⟨z,hz,hez⟩ := Finset.mem_map.mp hxj
    have e' := e.inj' hez
    exact (Finset.disjoint_left.mp (C.disjoint i j hn)) hy (e' ▸ hz)
  cross i j hn x hx y hy := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact (he u v).symm.trans (C.cross i j hn u hu v hv)

omit [Fintype V] [Fintype W] [DecidableEq I] in
theorem Copy.mem_map_carrier (C : Copy A Q s) (e : V ↪ W) (he : ∀ x y, A x y ↔ B (e x) (e y))
    {x : V} : e x ∈ (C.map e he).carrier ↔ x ∈ C.carrier := by
  rw [Copy.mem_carrier,Copy.mem_carrier]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp hi
    exact ⟨i,e.inj' eq ▸ hy⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_map.mpr ⟨x,hi,rfl⟩⟩

noncomputable def Copy.pull (C : Copy B Q s) (e : V ↪ W) [Nonempty V]
    (he : ∀ x y, A x y ↔ B (e x) (e y))
    (hr : ∀ x ∈ C.carrier, ∃ y, e y = x) : Copy A Q s := by
  classical
  let f := Function.invFun e
  have inv (i : I) (x : W) (hx : x ∈ C.part i) : e (f x) = x :=
    Function.invFun_eq (hr x (C.mem_carrier.mpr ⟨i,hx⟩))
  refine ⟨fun i => (C.part i).image f, ?_, ?_, ?_⟩
  · intro i
    refine Eq.trans ?_ (C.size i)
    apply Finset.card_image_iff.mpr
    intro x hx y hy e'
    exact (inv i x hx).symm.trans ((congrArg e e').trans (inv i y hy))
  · intro i j hne
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,ha,e₁⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,e₂⟩ := Finset.mem_image.mp hy
    have eq := (inv i a ha).symm.trans ((congrArg e (e₁.trans e₂.symm)).trans (inv j b hb))
    exact Finset.disjoint_left.mp (C.disjoint i j hne) ha (eq.symm ▸ hb)
  · intro i j hne x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (he (f a) (f b)).trans (by rw [inv i a ha,inv j b hb]; exact C.cross i j hne a ha b hb)

omit [Fintype V] [Fintype W] [DecidableEq I] in
theorem Copy.mem_pull_carrier (C : Copy B Q s) (e : V ↪ W) [Nonempty V]
    (he : ∀ x y, A x y ↔ B (e x) (e y))
    (hr : ∀ x ∈ C.carrier, ∃ y, e y = x) {x : V} :
    x ∈ (C.pull e he hr).carrier ↔ e x ∈ C.carrier := by
  classical
  rw [Copy.mem_carrier,Copy.mem_carrier]
  constructor
  · rintro ⟨i,hi⟩
    change x ∈ (C.part i).image (Function.invFun e) at hi
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hi
    have ii : e (Function.invFun e a) = a :=
      Function.invFun_eq (hr a (C.mem_carrier.mpr ⟨i,ha⟩))
    exact ⟨i,by rw [← eq,ii]; exact ha⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_image.mpr ⟨e x,hi,Function.leftInverse_invFun e.injective x⟩⟩

def PlusCopy (A : V → V → Prop) (Q : I → I → Prop) (s : ℕ) : Prop :=
  ∃ C : Copy A Q s, ∃ u v, A u v ∧ u ∉ C.carrier ∧ v ∉ C.carrier

def Insert (A : V → V → Prop) (a b : V) (x y : V) : Prop :=
  A x y ∨ (x = a ∧ y = b)

def LiteralSat (A : V → V → Prop) (Q : I → I → Prop) (s : ℕ) : Prop :=
  ¬ PlusCopy A Q s ∧ ∀ a b, a ≠ b → ¬ Adj A a b → PlusCopy (Insert A a b) Q s

def Isolated (A : V → V → Prop) (x : V) : Prop := ∀ y, ¬ Adj A x y

omit [Fintype V] in
theorem Copy.two_neighbors {A : V → V → Prop} (C : Copy A Q s) (hQ : Complete Q)
    (hs : 2 ≤ s) (hq : 2 ≤ Fintype.card I) {x : V} (hx : x ∈ C.carrier) :
    ∃ y z, y ≠ z ∧ Adj A x y ∧ Adj A x z := by
  obtain ⟨i,hxi⟩ := C.mem_carrier.mp hx
  have hcount : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hcount
  have ne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hs' : 1 < (C.part j).card := by rw [C.size]; omega
  obtain ⟨y,hy,z,hz,hne⟩ := Finset.one_lt_card.mp hs'
  exact ⟨y,z,hne,C.adj_of_classes hQ ne hxi hy,C.adj_of_classes hQ ne hxi hz⟩

omit [Fintype V] in
theorem insert_old_copy (hQ : Complete Q) (hs : 2 ≤ s) (hq : 2 ≤ Fintype.card I)
    (h : LiteralSat A Q s) {a b : V} (hn : a ≠ b) (ha : Isolated A a) :
    ∃ C : Copy A Q s, a ∉ C.carrier ∧ b ∉ C.carrier := by
  obtain ⟨C,u,v,huv,hu,hv⟩ := h.2 a b hn (ha b)
  have han : a ∉ C.carrier := by
    intro hac
    obtain ⟨y,z,hyz,hy,hz⟩ := C.two_neighbors hQ hs hq hac
    have only (w : V) (hw : Adj (Insert A a b) a w) : w = b := by
      rcases hw with (h'|⟨_,h'⟩)|(h'|⟨_,h'⟩)
      · exact (ha w (Or.inl h')).elim
      · exact h'
      · exact (ha w (Or.inr h')).elim
      · exact (hn h').elim
    exact hyz ((only y hy).trans (only z hz).symm)
  let D : Copy A Q s :=
    ⟨C.part,C.size,C.disjoint,fun i j e x hx y hy =>
      ⟨fun h => (C.cross i j e x hx y hy).mp (Or.inl h),
       fun h => ((C.cross i j e x hx y hy).mpr h).elim id
        (fun h => (han (h.1 ▸ C.mem_carrier.mpr ⟨i,hx⟩)).elim)⟩⟩
  rcases huv with h'|⟨rfl,rfl⟩
  · exact (h.1 ⟨D,u,v,h',hu,hv⟩).elim
  · exact ⟨D,han,hv⟩

abbrev Active (A : W → W → Prop) := {x : W // ∃ y, Adj A x y}

noncomputable instance activeFintype (A : W → W → Prop) : Fintype (Active A) :=
  Fintype.ofFinite _

def activeArc (A : W → W → Prop) (x y : Active A) := A x.1 y.1

abbrev edgeInclusion (A : W → W → Prop) : Active A ↪ W := ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype W] in
theorem sat_core_rules (hQ : Complete Q) (hs : 2 ≤ s) (hq : 2 ≤ Fintype.card I)
    (h : LiteralSat B Q s) {a b : W} (hab : a ≠ b)
    (ha : Isolated B a) (_hb : Isolated B b) :
    Nonempty (Copy (activeArc B) Q s) ∧ CoreRules (activeArc B) Q s := by
  classical
  obtain ⟨C,hCa,hCb⟩ := insert_old_copy hQ hs hq h hab ha
  have inActive (D : Copy B Q s) (x : W) (hx : x ∈ D.carrier) :
      ∃ y : Active B, edgeInclusion B y = x := by
    obtain ⟨y,z,_,hy,_⟩ := D.two_neighbors hQ hs hq hx
    exact ⟨⟨x,y,hy⟩,rfl⟩
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hI
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size i]; omega)
  let _ : Nonempty (Active B) := ⟨(inActive C x (C.part_subset i hx)).choose⟩
  let pull (D : Copy B Q s) : Copy (activeArc B) Q s :=
    D.pull (edgeInclusion B) (fun _ _ => Iff.rfl) (inActive D)
  refine ⟨⟨pull C⟩,⟨?_,?_,?_⟩⟩
  · intro D x hx y hy hxy
    let E := D.map (edgeInclusion B) (fun _ _ => Iff.rfl)
    have hx' : x.1 ∉ E.carrier := fun h' => hx ((D.mem_map_carrier (edgeInclusion B) (fun _ _ => Iff.rfl)).mp h')
    have hy' : y.1 ∉ E.carrier := fun h' => hy ((D.mem_map_carrier (edgeInclusion B) (fun _ _ => Iff.rfl)).mp h')
    exact hxy.elim (fun h' => h.1 ⟨E,x.1,y.1,h',hx',hy'⟩) (fun h' => h.1 ⟨E,y.1,x.1,h',hy',hx'⟩)
  · intro x
    have ne : a ≠ x.1 := by
      intro e
      obtain ⟨y,hy⟩ := x.2
      exact ha y (e.symm ▸ hy)
    obtain ⟨D,_,hx⟩ := insert_old_copy hQ hs hq h ne ha
    exact ⟨pull D,fun h' => hx ((D.mem_pull_carrier (edgeInclusion B)
      (fun _ _ => Iff.rfl) (inActive D)).mp h')⟩
  · intro x
    obtain ⟨y,hy⟩ := x.2
    exact ⟨⟨y,x.1,hy.symm⟩,hy⟩

end OrientedBlowup

namespace OrientedBlowup

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype X] [DecidableEq X]
variable {Q : I → I → Prop} {R : J → J → Prop} {s : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem commonCard_prime (hp : IsPrime Q) (hc : CommonCard R Q)
    (hj : 4 ≤ Fintype.card J) : IsPrime R := by
  classical
  intro M hm
  by_contra hn
  have hs : ¬ M.Subsingleton := fun h => hn (Or.inl h)
  have notall : M ≠ Set.univ := fun h => hn (Or.inr h)
  obtain ⟨a,ha,b,hb,hab⟩ : ∃ a ∈ M, ∃ b ∈ M, a ≠ b := by
    by_contra h'
    apply hs
    intro x hx y hy
    by_contra eq
    exact h' ⟨x,hx,y,hy,eq⟩
  obtain ⟨z,hz⟩ : ∃ z, z ∉ M := by
    by_contra h'
    exact notall (Set.eq_univ_of_forall (fun z => not_not.mp (fun h'0 => h' ⟨z,h'0⟩)))
  obtain ⟨w,hwa,hwb,hwz⟩ : ∃ w : J, w ≠ a ∧ w ≠ b ∧ w ≠ z := by
    by_contra h'
    have sub : (Finset.univ : Finset J) ⊆ {a,b,z} := by
      intro w _
      by_contra e
      exact h' ⟨w,fun h => e (by simp [h]),fun h => e (by simp [h]),fun h => e (by simp [h])⟩
    have hh := Finset.card_le_card sub
    rw [Finset.card_univ, show ({a,b,z} : Finset J).card = 3 from
      Finset.card_eq_three.mpr ⟨a,b,z,hab,fun h => hz (h ▸ ha),fun h => hz (h ▸ hb),rfl⟩] at hh
    omega
  obtain ⟨e,he⟩ := hc w
  let S : Set I := {v | (e v).1 ∈ M}
  have mod : IsModule Q S := by
    intro i hi x hx y hy
    exact (he i x).trans ((hm _ hi _ hx _ hy).trans (he i y).symm)
  rcases hp S mod with h | h
  · have ea : e.symm ⟨a,hwa.symm⟩ ∈ S := by simpa [S]
    have eb : e.symm ⟨b,hwb.symm⟩ ∈ S := by simpa [S]
    have ex := congrArg (fun x : I => (e x).1) (h ea eb)
    exact hab (by simpa using ex)
  · have ez : e.symm ⟨z,hwz.symm⟩ ∈ S := by rw [h]; trivial
    exact hz (by simpa [S] using ez)

def Expanded (R : J → J → Prop) (s : ℕ) (X : Type*) :
    ((J × Fin s) ⊕ X) → ((J × Fin s) ⊕ X) → Prop
  | .inl a, .inl b => R a.1 b.1
  | _, _ => False

private def place (s : ℕ) (X : Type*) (j : J) (p : Fin s) : (J × Fin s) ⊕ X :=
  Sum.inl (j,p)

private noncomputable def cardPlace (s : ℕ) (X : Type*) (j : J) :
    {k : J // k ≠ j} × Fin s ↪ (J × Fin s) ⊕ X :=
  ⟨fun p => place s X p.1.1 p.2, by
    intro a b h
    have ee : (a.1.1,a.2) = (b.1.1,b.2) := Sum.inl.inj h
    exact Prod.ext (Subtype.ext (congrArg (fun p : J × Fin s => p.1) ee))
      (congrArg (fun p : J × Fin s => p.2) ee)⟩

private noncomputable def cardVertices (s : ℕ) (X : Type*) (j : J) :
    Finset ((J × Fin s) ⊕ X) :=
  Finset.univ.map (cardPlace s X j)

omit [Fintype X] [DecidableEq X] in
private theorem mem_cardVertices {j k : J} {p : Fin s} :
    place s X k p ∈ cardVertices s X j ↔ k ≠ j := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp h
    have e : (a.1.1,a.2) = (k,p) := Sum.inl.inj ha
    have ee : a.1.1 = k := congrArg (fun p : J × Fin s => p.1) e
    exact ee ▸ a.1.2
  · intro ne
    exact Finset.mem_map.mpr ⟨(⟨k,ne⟩,p),Finset.mem_univ _,rfl⟩

omit [DecidableEq I] [Fintype X] [DecidableEq X] in
private theorem card_cardVertices (hc : CommonCard R Q) (j : J) :
    (cardVertices s X j).card = Fintype.card I*s := by
  obtain ⟨e,he⟩ := hc j
  simp [cardVertices,Fintype.card_prod,← Fintype.card_congr e]

private noncomputable def cardAsCopy (hc : CommonCard R Q) (j : J) :
    Copy (Expanded R s X) Q s := by
  classical
  let e := (hc j).choose
  have he := (hc j).choose_spec
  let f (i : I) (p : Fin s) := place s X (e i).1 p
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
private theorem cardAsCopy_carrier (hc : CommonCard R Q) (j : J) :
    (cardAsCopy (s := s) (X := X) hc j).carrier = cardVertices s X j := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Copy.mem_carrier] at hx
    obtain ⟨i,hi⟩ := hx
    change x ∈ Finset.univ.image (fun p : Fin s => place s X ((hc j).choose i).1 p) at hi
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
    exact mem_cardVertices.mpr ((hc j).choose i).2
  · rw [card_cardVertices hc,Copy.carrier_size]

omit [Fintype J] [Fintype X] in
private theorem expanded_has_no_isolates_in_copy (hQ : Complete Q) (hs : 2 ≤ s)
    (hq : 2 ≤ Fintype.card I) (C : Copy (Expanded R s X) Q s) {x : (J × Fin s) ⊕ X}
    (hx : x ∈ C.carrier) : ∃ j p, x = place s X j p := by
  rcases x with (⟨j,p⟩ | h)
  · exact ⟨j,p,rfl⟩
  · obtain ⟨y,z,_,hy,_⟩ := C.two_neighbors hQ hs hq hx
    rcases y <;> exact (hy.elim id id).elim

omit [Fintype X] in
private theorem expanded_copy_omits_class (hT : Tournament Q) (hP : IsPrime Q)
    (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I) (hR : Tournament R) (hc : CommonCard R Q)
    (hJ : Fintype.card J = Fintype.card I+1)
    (C : Copy (Expanded R s X) Q s) :
    ∃ j : J, ∀ p : Fin s, place s X j p ∉ C.carrier := by
  classical
  by_contra hn
  have all (j : J) : ∃ p : Fin s, place s X j p ∈ C.carrier := by
    by_contra h'
    exact hn ⟨j,fun p hp => h' ⟨p,hp⟩⟩
  let p (j : J) := (all j).choose
  let z (j : J) := place s X j (p j)
  have hz (j : J) : z j ∈ C.carrier := (all j).choose_spec
  let f (j : J) : I := (C.mem_carrier.mp (hz j)).choose
  have hf (j : J) : z j ∈ C.part (f j) := (C.mem_carrier.mp (hz j)).choose_spec
  have onto : Function.Surjective f := by
    intro i
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size i]; omega)
    obtain ⟨j,b,rfl⟩ := expanded_has_no_isolates_in_copy hT.2 hs (by omega) C (C.part_subset i hx)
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
  rcases commonCard_prime hP hc (by omega) M im with h | h
  · exact ne (h (show f a = f a from rfl) (show f b = f a from eq.symm))
  · have hcount : 0 < (Finset.univ.erase (f a)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hcount
    obtain ⟨j,hj⟩ := onto i
    have hmem : j ∈ M := by rw [h]; trivial
    exact (Finset.mem_erase.mp hi).1 (hj.symm.trans hmem)

omit [Fintype X] in
theorem expanded_sat (hT : Tournament Q) (hP : IsPrime Q) (hs : 2 ≤ s)
    (hq : 3 ≤ Fintype.card I) (hR : Tournament R) (hc : CommonCard R Q)
    (hJ : Fintype.card J = Fintype.card I+1) :
    LiteralSat (Expanded R s X) Q s := by
  classical
  constructor
  · rintro ⟨C,x,y,hxy,hx,hy⟩
    obtain ⟨j,hj⟩ := expanded_copy_omits_class hT hP hs hq hR hc hJ C
    have sub : C.carrier ⊆ cardVertices s X j := by
      intro w hw
      obtain ⟨k,p,rfl⟩ := expanded_has_no_isolates_in_copy hT.2 hs (by omega) C hw
      apply mem_cardVertices.mpr
      intro e
      exact hj p (e ▸ hw)
    have eq : C.carrier = cardVertices s X j :=
      Finset.eq_of_subset_of_card_le sub (by rw [C.carrier_size,card_cardVertices hc])
    rcases x with (⟨a,p⟩ | u) <;> rcases y with (⟨b,q⟩ | v)
    · have ha : a = j := by
        by_contra hn
        exact hx (eq.symm ▸ (mem_cardVertices.mpr hn : place s X a p ∈ cardVertices s X j))
      have hb : b = j := by
        by_contra hn
        exact hy (eq.symm ▸ (mem_cardVertices.mpr hn : place s X b q ∈ cardVertices s X j))
      exact hR.1.1 j (by simpa [Expanded,ha,hb] using hxy)
    · exact hxy
    · exact hxy
    · exact hxy
  · intro x y he hn
    have jex : ∃ j : J, x ∉ cardVertices s X j ∧ y ∉ cardVertices s X j := by
      rcases x with (⟨a,p⟩ | u) <;> rcases y with (⟨b,q⟩ | v)
      · have ae : a = b := by
          by_contra nne
          exact hn (hR.2 a b nne)
        exact ⟨a,fun h => (mem_cardVertices.mp h) rfl,fun h => (mem_cardVertices.mp h) ae.symm⟩
      · exact ⟨a,fun h => (mem_cardVertices.mp h) rfl,fun h => by
          obtain ⟨z,_,he⟩ := Finset.mem_map.mp h; cases he⟩
      · refine ⟨b,?_,?_⟩
        · intro h
          obtain ⟨z,_,he⟩ := Finset.mem_map.mp h
          cases he
        · exact fun h => (mem_cardVertices.mp h) rfl
      · have hpos : 0 < Fintype.card J := by omega
        obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
        refine ⟨j,?_ ,?_⟩ <;> intro hh <;> obtain ⟨z,_,he⟩ := Finset.mem_map.mp hh <;> cases he
    obtain ⟨j,hx,hy⟩ := jex
    let C₀ := cardAsCopy (s := s) (X := X) hc j
    let C : Copy (Insert (Expanded R s X) x y) Q s :=
      ⟨C₀.part,C₀.size,C₀.disjoint,fun i k ne a ha b hb =>
        ⟨fun h => h.elim (fun h => (C₀.cross i k ne a ha b hb).mp h)
          (fun h => (hx (by
            rw [← cardAsCopy_carrier hc j]; exact h.1 ▸ C₀.part_subset i ha)).elim),
         fun h => Or.inl ((C₀.cross i k ne a ha b hb).mpr h)⟩⟩
    have hcar : C.carrier = cardVertices s X j := cardAsCopy_carrier (s := s) (X := X) hc j
    exact ⟨C,x,y,Or.inr ⟨rfl,rfl⟩,
      fun h => hx (hcar ▸ h),fun h => hy (hcar ▸ h)⟩

end OrientedBlowup



namespace OrientedBlowup

open scoped BigOperators

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

noncomputable def arcs (A : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun p => A p.1 p.2)

omit [DecidableEq V] in
theorem mem_arcs {A : V → V → Prop} {p : V×V} :
    p ∈ arcs A ↔ A p.1 p.2 := by
  classical
  simp [arcs]

theorem quotient_count {A : V → V → Prop} {R : J → J → Prop}
    (f : V → J) (h : ∀ x y, A x y ↔ R (f x) (f y)) {s : ℕ}
    (hf : ∀ j, (Finset.univ.filter (fun x => f x = j)).card = s) :
    (arcs A).card = (arcs R).card * (s*s) := by
  classical
  let U (p : J×J) := (Finset.univ.filter (fun x => f x = p.1)).product
    (Finset.univ.filter (fun y => f y = p.2))
  have mem (p : J×J) (q : V×V) : q ∈ U p ↔ f q.1 = p.1 ∧ f q.2 = p.2 := by
    simp [U]
  have eq : arcs A = (arcs R).biUnion U := by
    ext p
    rw [mem_arcs,h,Finset.mem_biUnion]
    constructor
    · intro hr
      exact ⟨(f p.1,f p.2),mem_arcs.mpr hr,(mem _ _).mpr ⟨rfl,rfl⟩⟩
    · rintro ⟨q,hq,hp⟩
      obtain ⟨hh₁,hh₂⟩ := (mem q p).mp hp
      rw [hh₁,hh₂]
      exact mem_arcs.mp hq
  have dis : (arcs R : Set (J×J)).PairwiseDisjoint U := by
    intro p hp q hq hn
    change Disjoint (U p) (U q)
    rw [Finset.disjoint_left]
    intro x hxp hxq
    obtain ⟨h₁,h₂⟩ := (mem p x).mp hxp
    obtain ⟨h₃,h₄⟩ := (mem q x).mp hxq
    exact hn (Prod.ext (h₁.symm.trans h₃) (h₂.symm.trans h₄))
  rw [eq,Finset.card_biUnion dis]
  simp [U,Finset.card_product,hf]

theorem tournament_arcs {R : J → J → Prop} (hR : Tournament R) :
    (arcs R).card = (Fintype.card J).choose 2 := by
  classical
  let swap : (J×J) ↪ (J×J) := ⟨Prod.swap,Prod.swap_injective⟩
  let row (j : J) := ({j} : Finset J).product (Finset.univ.erase j)
  let off := (Finset.univ : Finset J).biUnion row
  have memo (p : J×J) : p ∈ off ↔ p.1 ≠ p.2 := by
    rcases p with ⟨p,q⟩
    simp [off,row,eq_comm]
  have mrev (p : J×J) : p ∈ (arcs R).map swap ↔ R p.2 p.1 := by
    rcases p with ⟨p,q⟩
    constructor
    · intro h
      obtain ⟨⟨b,a⟩,h',e⟩ := Finset.mem_map.mp h
      have hh : (a,b) = (p,q) := e
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl,rfl⟩ := hh
      exact mem_arcs.mp h'
    · intro h
      exact Finset.mem_map.mpr ⟨(q,p), mem_arcs.mpr h,rfl⟩
  have eq : off = arcs R ∪ (arcs R).map swap := by
    ext p
    rw [memo,Finset.mem_union,mem_arcs,mrev]
    exact ⟨hR.2 _ _,fun h e => h.elim
      (fun z => hR.1.1 _ (e ▸ z)) (fun z => hR.1.1 _ (e ▸ z))⟩
  have dis : Disjoint (arcs R) ((arcs R).map swap) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact hR.1.2 a.1 a.2 (mem_arcs.mp ha) ((mrev a).mp hb)
  have disRow : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint row := by
    intro a ha b hb hn
    change Disjoint (row a) (row b)
    rw [Finset.disjoint_left]
    intro p hp hq
    have e₁ : p.1 = a := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have e₂ : p.1 = b := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    exact hn (e₁.symm.trans e₂)
  have hcard : off.card = Fintype.card J*(Fintype.card J-1) := by
    change ((Finset.univ : Finset J).biUnion row).card = _
    rw [Finset.card_biUnion disRow]
    simp [row,Finset.card_erase_of_mem]
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_map] at hcard
  rw [Nat.choose_two_right,← hcard]
  omega

end OrientedBlowup

namespace OrientedBlowup

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable {A : W → W → Prop} {Q : I → I → Prop} {s : ℕ}

omit [DecidableEq W] in
theorem arc_count_active (A : W → W → Prop) :
    (arcs (activeArc A)).card = (arcs A).card := by
  classical
  let e : (Active A × Active A) ↪ (W × W) :=
    ⟨fun p => (p.1.1,p.2.1),fun _ _ h => Prod.ext
      (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  have eq : (arcs (activeArc A)).map e = arcs A := by
    ext p
    rw [Finset.mem_map,mem_arcs]
    constructor
    · rintro ⟨q,hq,rfl⟩
      change A q.1.1 q.2.1
      exact (mem_arcs (A := activeArc A)).mp hq
    · intro hp
      let x : Active A := ⟨p.1,p.2,Or.inl hp⟩
      let y : Active A := ⟨p.2,p.1,Or.inr hp⟩
      exact ⟨(x,y),mem_arcs.mpr hp,Prod.ext rfl rfl⟩
  rw [← eq,Finset.card_map]

theorem fiber_card_actual {B : W → W → Prop} (h : Blocks B s) (hno : ∀ x, ¬ B x x)
    (j : Classes B) : (Finset.univ.filter (fun x => classOf B x = j)).card = s := by
  have eq : Finset.univ.filter (fun x => classOf B x = j) = j.1 := by
    classical
    ext x
    simp [belongs_class h hno]
  rw [eq,class_size h j]

def HasCompletion (Q : I → I → Prop) : Prop :=
  ∃ R : Fin (Fintype.card I+1) → Fin (Fintype.card I+1) → Prop,
    Tournament R ∧ CommonCard R Q

omit [Fintype I] [DecidableEq I] in
theorem transport_common {J K : Type*} (e : J ≃ K) (R : J → J → Prop)
    (h : CommonCard R Q) :
    CommonCard (fun i j => R (e.symm i) (e.symm j)) Q := by
  intro k
  obtain ⟨f,hf⟩ := h (e.symm k)
  let g : {j : J // j ≠ e.symm k} ≃ {j : K // j ≠ k} :=
    { toFun := fun j => ⟨e j.1,fun h => j.2 (e.injective (h.trans (e.apply_symm_apply k).symm))⟩
      invFun := fun j => ⟨e.symm j.1,fun h => j.2 (e.symm.injective h)⟩
      left_inv := fun j => Subtype.ext (e.symm_apply_apply j.1)
      right_inv := fun j => Subtype.ext (e.apply_symm_apply j.1) }
  refine ⟨f.trans g,?_⟩
  intro x y
  change Q x y ↔ R (e.symm (e (f x).1)) (e.symm (e (f y).1))
  simpa only [e.symm_apply_apply] using hf x y

theorem literal_sat_forward (hA : Oriented A) (hT : Tournament Q) (hp : IsPrime Q)
    (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (h : LiteralSat A Q s) {a b : W} (hab : a ≠ b)
    (ha : Isolated A a) (hb : Isolated A b) :
    HasCompletion Q ∧ (arcs A).card = s*s*(Fintype.card I+1).choose 2 := by
  classical
  obtain ⟨⟨C⟩,hcore⟩ := sat_core_rules hT.2 hs (by omega) h hab ha hb
  have hor : Oriented (activeArc A) :=
    ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  obtain ⟨hsize,hR,hcard,hpart,huniform⟩ := core_classification_all C hcore hor hT hp hs hq
  have hblocks : Blocks (activeArc A) s := core_blocks_universal hcore hT.2 hor.1 hsize hq hs
  have hn := class_card hblocks hor.1 (show 0<s by omega)
  rw [hsize] at hn
  have hcount : Fintype.card (Classes (activeArc A)) = Fintype.card I+1 :=
    (Nat.eq_of_mul_eq_mul_right (show 0<s by omega) hn).symm
  let e : Classes (activeArc A) ≃ Fin (Fintype.card I+1) :=
    Fintype.equivFinOfCardEq hcount
  let R (x y : Fin (Fintype.card I+1)) :=
    quotientArc (activeArc A) (e.symm x) (e.symm y)
  constructor
  · have hRT : Tournament R :=
      ⟨⟨fun x => hR.1.1 _,fun x y => hR.1.2 _ _⟩,
        fun x y h => hR.2 _ _ (fun h' => h (e.symm.injective h'))⟩
    exact ⟨R,hRT,transport_common e _ hcard⟩
  · rw [← arc_count_active A]
    rw [quotient_count (classOf (activeArc A)) huniform (fiber_card_actual hblocks hor.1)]
    rw [tournament_arcs hR,hcount,Nat.mul_comm]

theorem expanded_oriented {J X : Type*} {R : J → J → Prop} (hR : Oriented R) :
    Oriented (Expanded R s X) := by
  refine ⟨?_,?_⟩
  · rintro (a|a)
    · exact hR.1 _
    · exact id
  · rintro (a|a) (b|b)
    · exact hR.2 _ _
    · exact False.elim
    · exact False.elim
    · exact False.elim

theorem literal_sat_converse {X : Type*} [Fintype X] [DecidableEq X] (hT : Tournament Q)
    (hp : IsPrime Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I) (hc : HasCompletion Q)
    {a b : X} (hab : a ≠ b) :
    ∃ B : ((Fin (Fintype.card I+1) × Fin s) ⊕ X) →
            ((Fin (Fintype.card I+1) × Fin s) ⊕ X) → Prop,
      Oriented B ∧ LiteralSat B Q s ∧ Isolated B (Sum.inr a) ∧ Isolated B (Sum.inr b) ∧
      (arcs B).card = s*s*(Fintype.card I+1).choose 2 := by
  obtain ⟨R,hR,hRc⟩ := hc
  let B := Expanded R s X
  have hB := expanded_oriented (s := s) (X := X) hR.1
  have hsat : LiteralSat B Q s := expanded_sat hT hp hs (by omega) hR hRc (Fintype.card_fin _)
  have hiso (x : X) : Isolated B (Sum.inr x) := by
    rintro (y|y) h
    · exact h.elim id id
    · exact h.elim id id
  have hcount := (literal_sat_forward hB hT hp hs hq hsat
    (fun h => hab (Sum.inr.inj h)) (hiso a) (hiso b)).2
  exact ⟨B,hB,hsat,hiso a,hiso b,hcount⟩

end OrientedBlowup




namespace OrientedBlowup

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable {A : W → W → Prop} {Q : I → I → Prop} {s : ℕ}

noncomputable def actives (A : W → W → Prop) : Finset W := by
  classical
  exact Finset.univ.filter (fun x => ∃ y, Adj A x y)

omit [DecidableEq W] in
theorem mem_actives {x : W} : x ∈ actives A ↔ ∃ y, Adj A x y := by
  classical
  simp [actives]

theorem actives_arc_bound (A : W → W → Prop) : (actives A).card ≤ 2*(arcs A).card := by
  classical
  let ends (p : W×W) : Finset W := {p.1,p.2}
  have sub : actives A ⊆ (arcs A).biUnion ends := by
    intro x h
    obtain ⟨y,hxy⟩ := mem_actives.mp h
    rcases hxy with hxy | hyx
    · exact Finset.mem_biUnion.mpr ⟨(x,y),mem_arcs.mpr hxy,by simp [ends]⟩
    · exact Finset.mem_biUnion.mpr ⟨(y,x),mem_arcs.mpr hyx,by simp [ends]⟩
  have hh : ((arcs A).biUnion ends).card ≤ ∑ p ∈ arcs A, (ends p).card :=
    Finset.card_biUnion_le
  have hi : ∑ p ∈ arcs A, (ends p).card ≤ ∑ p ∈ arcs A, (2:ℕ) := by
    apply Finset.sum_le_sum
    intro p hp
    change ({p.1,p.2} : Finset W).card ≤ 2
    rcases Finset.card_pair_eq_one_or_two (a := p.1) (b := p.2) with e | e <;> omega
  exact (Finset.card_le_card sub).trans (hh.trans (hi.trans (by simp [Nat.mul_comm])))

theorem two_isolates_of_large (h : 2*(arcs A).card+2 ≤ Fintype.card W) :
    ∃ a b : W, a ≠ b ∧ Isolated A a ∧ Isolated A b := by
  classical
  have hi : 1 < (actives A)ᶜ.card := by
    rw [Finset.card_compl]
    have hbound := actives_arc_bound A
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hi
  refine ⟨a,b,hab,?_ ,?_⟩
  · intro y h'
    exact (Finset.mem_compl.mp ha) (mem_actives.mpr ⟨y,h'⟩)
  · intro y h'
    exact (Finset.mem_compl.mp hb) (mem_actives.mpr ⟨y,h'⟩)

def constSize (I : Type*) [Fintype I] (s : ℕ) : ℕ :=
  s*s*(Fintype.card I+1).choose 2

/-- All sufficiently sparse saturated hosts, independently of labels,
    force the completion and have the same exact number of arcs. -/
theorem eventual_lower_literal (hA : Oriented A) (hT : Tournament Q)
    (hp : IsPrime Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (h : LiteralSat A Q s) (hn : 2*constSize I s+2 ≤ Fintype.card W)
    (he : (arcs A).card ≤ constSize I s) :
    HasCompletion Q ∧ (arcs A).card = constSize I s := by
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  exact literal_sat_forward hA hT hp hs hq h hab ha hb

theorem no_completion_linear_lower (hA : Oriented A) (hT : Tournament Q)
    (hp : IsPrime Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (h : LiteralSat A Q s) (hn : ¬ HasCompletion Q) :
    Fintype.card W ≤ 2*(arcs A).card+1 := by
  by_contra fail
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  exact hn (literal_sat_forward hA hT hp hs hq h hab ha hb).1

end OrientedBlowup




namespace OrientedBlowup

variable {W V I : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

def relabel (e : V ≃ W) (A : V → V → Prop) (x y : W) : Prop :=
  A (e.symm x) (e.symm y)

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
theorem relabel_oriented (e : V ≃ W) (h : Oriented A) : Oriented (relabel e A) :=
  ⟨fun _ => h.1 _,fun _ _ => h.2 _ _⟩

omit [Fintype W] [Fintype V] [DecidableEq I] in
theorem plus_relabel (e : V ≃ W) : PlusCopy (relabel e A) Q s ↔ PlusCopy A Q s := by
  constructor
  · rintro ⟨C,x,y,hxy,hx,hy⟩
    have hh : ∀ a b, relabel e A a b ↔ A (e.symm a) (e.symm b) := fun _ _ => Iff.rfl
    exact ⟨C.map e.symm.toEmbedding hh,e.symm x,e.symm y,hxy,
      fun h => hx ((C.mem_map_carrier e.symm.toEmbedding hh).mp h),
      fun h => hy ((C.mem_map_carrier e.symm.toEmbedding hh).mp h)⟩
  · rintro ⟨C,x,y,hxy,hx,hy⟩
    have hh : ∀ a b, A a b ↔ relabel e A (e a) (e b) := by
      intro a b
      simp [relabel]
    exact ⟨C.map e.toEmbedding hh,e x,e y,(hh x y).mp hxy,
      fun h => hx ((C.mem_map_carrier e.toEmbedding hh).mp h),
      fun h => hy ((C.mem_map_carrier e.toEmbedding hh).mp h)⟩

omit [Fintype W] [Fintype V] [DecidableEq I] in
theorem relabel_sat (e : V ≃ W) (h : LiteralSat A Q s) :
    LiteralSat (relabel e A) Q s := by
  refine ⟨fun h' => h.1 ((plus_relabel e).mp h'),?_⟩
  intro x y he hn
  have inserted : Insert (relabel e A) x y =
      relabel e (Insert A (e.symm x) (e.symm y)) := by
    funext a b
    exact propext (by simp [Insert,relabel])
  rw [inserted,plus_relabel]
  exact h.2 _ _ (fun h => he (e.symm.injective h)) hn

theorem relabel_count (e : V ≃ W) : (arcs (relabel e A)).card = (arcs A).card := by
  classical
  have fib (v : V) : (Finset.univ.filter (fun x : W => e.symm x = v)).card = 1 := by
    have eq : Finset.univ.filter (fun x : W => e.symm x = v) = {e v} := by
      ext w
      simp [Equiv.symm_apply_eq]
    rw [eq,Finset.card_singleton]
  simpa [relabel] using (quotient_count (A := relabel e A) e.symm (fun _ _ => Iff.rfl) fib)

theorem exact_at_order (hT : Tournament Q) (hp : IsPrime Q) (hs : 2 ≤ s)
    (hq : 3 ≤ Fintype.card I) (hc : HasCompletion Q)
    (hn : 2*constSize I s+2 ≤ Fintype.card W)
    (hn' : (Fintype.card I+1)*s+2 ≤ Fintype.card W) :
    (∃ B : W → W → Prop, Oriented B ∧ LiteralSat B Q s ∧ (arcs B).card = constSize I s) ∧
    ∀ B : W → W → Prop, Oriented B → LiteralSat B Q s → constSize I s ≤ (arcs B).card := by
  classical
  constructor
  · let t := Fintype.card W - (Fintype.card I+1)*s
    have ht : 2 ≤ t := by omega
    let a : Fin t := ⟨0,by omega⟩
    let b : Fin t := ⟨1,by omega⟩
    have ab : a ≠ b := fun h => by have h' := congrArg Fin.val h; exact Nat.zero_ne_one h'
    obtain ⟨B,hB,hBS,_,_,hc⟩ := literal_sat_converse hT hp hs hq hc ab
    have heq : Fintype.card ((Fin (Fintype.card I+1) × Fin s) ⊕ Fin t) = Fintype.card W := by
      simp [Fintype.card_sum,Fintype.card_prod,t]
      omega
    let e := Fintype.equivOfCardEq heq
    exact ⟨relabel e B,relabel_oriented e hB,relabel_sat e hBS,(relabel_count (A := B) e).trans hc⟩
  · intro B hB hsat
    by_contra e
    have hh := (eventual_lower_literal hB hT hp hs hq hsat hn (by omega)).2
    exact e hh.ge

end OrientedBlowup



namespace OrientedBlowup

variable {V I X : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [Fintype X] [DecidableEq X]
variable {A B : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem insert_oriented (h : Oriented A) {x y : V} (hne : x ≠ y) (hn : ¬ Adj A x y) :
    Oriented (Insert A x y) := by
  constructor
  · intro a ha
    rcases ha with ha | ⟨eq₁,eq₂⟩
    · exact h.1 _ ha
    · exact hne (eq₁.symm.trans eq₂)
  · intro a b hab hba
    rcases hab with hab|⟨rfl,rfl⟩ <;> rcases hba with hba|⟨h₁,h₂⟩
    · exact h.2 _ _ hab hba
    · exact hn (Or.inr (by simpa [h₁,h₂] using hab))
    · exact hn (Or.inr hba)
    · exact hne h₂

def Copy.enlarge (C : Copy A Q s) (hsub : ∀ x y, A x y → B x y)
    (hB : Oriented B) (hQ : Complete Q) : Copy B Q s where
  part := C.part
  size := C.size
  disjoint := C.disjoint
  cross i j hn a ha b hb := by
    constructor
    · intro hab
      rcases hQ i j hn with he | he
      · exact he
      · exact (hB.2 a b hab (hsub b a ((C.cross j i hn.symm b hb a ha).mpr he))).elim
    · intro he
      exact hsub a b ((C.cross i j hn a ha b hb).mpr he)

private noncomputable def initialCopy (Q : I → I → Prop) (s : ℕ) (X : Type*)
    [DecidableEq X] : Copy (Expanded Q s X) Q s := by
  classical
  refine ⟨fun i => Finset.univ.image (place s X i),?_,?_,?_⟩
  · intro i
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b e
      exact congrArg Prod.snd (Sum.inl.inj e)
  · intro i j hn
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hy
    exact hn (congrArg Prod.fst (Sum.inl.inj h.symm))
  · intro i j ne x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    rfl

omit [Fintype X] in
private theorem initial_no_plus (hT : Tournament Q) (hs : 2 ≤ s)
    (hq : 2 ≤ Fintype.card I) : ¬ PlusCopy (Expanded Q s X) Q s := by
  classical
  rintro ⟨C,x,y,hxy,hx,hy⟩
  let core : Finset ((I×Fin s) ⊕ X) := Finset.univ.map (Function.Embedding.inl)
  have incl : C.carrier ⊆ core := by
    intro w hw
    obtain ⟨i,p,rfl⟩ := expanded_has_no_isolates_in_copy hT.2 hs hq C hw
    exact Finset.mem_map.mpr ⟨(i,p),Finset.mem_univ _,rfl⟩
  have eq : C.carrier = core := Finset.eq_of_subset_of_card_le incl
    (by simp [core,Copy.carrier_size,Fintype.card_prod])
  rcases x with (a|a) <;> rcases y with (b|b)
  · exact hx (eq.symm ▸ (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩ : Sum.inl a ∈ core))
  · exact hxy
  · exact hxy
  · exact hxy

/-- Finite maximal extension with all arcs incident to the starting copy.
    Gives the literal linear upper bound, including in the no-completion case. -/
theorem linear_upper_literal (hT : Tournament Q) (hs : 2 ≤ s) (hq : 2 ≤ Fintype.card I) :
    ∃ B : ((I×Fin s) ⊕ X) → ((I×Fin s) ⊕ X) → Prop,
      Oriented B ∧ LiteralSat B Q s ∧
        (arcs B).card ≤ 2*(Fintype.card I*s)*Fintype.card ((I×Fin s) ⊕ X) := by
  classical
  let Y := (I×Fin s) ⊕ X
  let base : Y → Y → Prop := Expanded Q s X
  let touch (a b : Y) := a.isLeft = true ∨ b.isLeft = true
  let candidates : Set (Y → Y → Prop) :=
    {B | Oriented B ∧ ¬ PlusCopy B Q s ∧
         (∀ a b, base a b → B a b) ∧ (∀ a b, B a b → touch a b)}
  have init : base ∈ candidates := by
    refine ⟨expanded_oriented hT.1,initial_no_plus hT hs hq,fun _ _ h => h,?_⟩
    rintro (a|a) (b|b) h
    · exact Or.inl rfl
    · exact h.elim
    · exact h.elim
    · exact h.elim
  obtain ⟨B,hBmax⟩ := (Set.toFinite candidates).exists_maximalFor
    (fun B => (arcs B).card) candidates ⟨base,init⟩
  obtain ⟨hB,hfree,hbase,htouch⟩ := hBmax.1
  refine ⟨B,hB,⟨hfree,?_⟩,?_⟩
  · intro x y he hn
    by_cases hxy : touch x y
    · by_contra hp
      let D := Insert B x y
      have hm : D ∈ candidates := by
        refine ⟨insert_oriented hB he hn,hp,fun a b ha => Or.inl (hbase a b ha),?_⟩
        intro a b hb
        rcases hb with hb | ⟨rfl,rfl⟩
        · exact htouch a b hb
        · exact hxy
      have le : arcs B ⊆ arcs D := fun p hp => mem_arcs.mpr (Or.inl (mem_arcs.mp hp))
      have strict : arcs B ⊂ arcs D := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨le,fun e => hn (Or.inl (mem_arcs.mp (e.symm ▸
          (mem_arcs.mpr (Or.inr ⟨rfl,rfl⟩) : (x,y) ∈ arcs D))))⟩
      exact (not_le_of_gt (Finset.card_lt_card strict)) (hBmax.2 hm (Finset.card_le_card le))
    · let D := Insert B x y
      let C := (initialCopy Q s X).enlarge (fun a b h' => Or.inl (hbase a b h'))
        (insert_oriented hB he hn) hT.2
      have hx : x ∉ C.carrier := by
        intro hx
        obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
        change x ∈ Finset.univ.image (place s X i) at hi
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
        exact hxy (Or.inl rfl)
      have hy : y ∉ C.carrier := by
        intro hy
        obtain ⟨i,hi⟩ := C.mem_carrier.mp hy
        change y ∈ Finset.univ.image (place s X i) at hi
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
        exact hxy (Or.inr rfl)
      exact ⟨C,x,y,Or.inr ⟨rfl,rfl⟩,hx,hy⟩
  · let U : Finset (Y×Y) := Finset.univ.image (fun p : (I×Fin s)×Y => (Sum.inl p.1,p.2))
    let V : Finset (Y×Y) := Finset.univ.image (fun p : Y×(I×Fin s) => (p.1,Sum.inl p.2))
    have incl : arcs B ⊆ U ∪ V := by
      rintro ⟨a,b⟩ hab
      have hh := htouch a b (mem_arcs.mp hab)
      rcases hh with ha | hb
      · cases a with
        | inl a => exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
            ⟨(a,b),Finset.mem_univ _,rfl⟩))
        | inr a => cases ha
      · cases b with
        | inl b => exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
            ⟨(a,b),Finset.mem_univ _,rfl⟩))
        | inr b => cases hb
    have hu : U.card ≤ (Fintype.card I*s)*Fintype.card Y := by
      exact (Finset.card_image_le).trans (by simp [Fintype.card_prod])
    have hv : V.card ≤ Fintype.card Y*(Fintype.card I*s) := by
      exact (Finset.card_image_le).trans (by simp [Fintype.card_prod])
    have hh := (Finset.card_le_card incl).trans (Finset.card_union_le U V)
    rw [Nat.mul_comm (Fintype.card Y)] at hv
    have hbound := hh.trans (Nat.add_le_add hu hv)
    change (arcs B).card ≤ 2*(Fintype.card I*s)*Fintype.card Y
    rw [two_mul,Nat.add_mul]
    exact hbound

end OrientedBlowup



namespace OrientedBlowup

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable {A : W → W → Prop} {Q : I → I → Prop} {s : ℕ}

/-- The pattern consists of the independent blow-up and one disjoint arc.
    Fin 2 names the endpoints of that only separate arc. -/
def BlowupPlus (Q : I → I → Prop) (s : ℕ) :
    ((I×Fin s) ⊕ Fin 2) → ((I×Fin s) ⊕ Fin 2) → Prop
  | .inl a, .inl b => Q a.1 b.1
  | .inr a, .inr b => a = 0 ∧ b = 1
  | _, _ => False

private noncomputable def Copy.point (C : Copy A Q s) (i : I) (k : Fin s) : ↥(C.part i) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe (C.part i)).trans (C.size i))).symm k

private noncomputable def Copy.embed (C : Copy A Q s) : (I×Fin s) ↪ W :=
  ⟨fun p => (C.point p.1 p.2).1, by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    change (C.point i k).1 = (C.point j l).1 at h
    have e : i = j := C.unique_part (C.point i k).2 (h.symm ▸ (C.point j l).2)
    subst j
    have he : C.point i k = C.point i l := Subtype.ext h
    have eq := (Fintype.equivFinOfCardEq ((Fintype.card_coe (C.part i)).trans (C.size i))).symm.injective he
    subst l
    rfl⟩

omit [Fintype W] in
private theorem Copy.embed_mem (C : Copy A Q s) (p : I×Fin s) : C.embed p ∈ C.carrier :=
  C.part_subset p.1 (C.point p.1 p.2).2

omit [Fintype W] [DecidableEq I] in
private theorem copy_as_embedded (hA : Oriented A) (hQ : Tournament Q)
    (e : (I×Fin s) ↪ W) (he : ∀ a b, Q a.1 b.1 → A (e a) (e b)) :
    ∃ C : Copy A Q s, ∀ x, x ∈ C.carrier ↔ ∃ z, e z = x := by
  classical
  let T (i : I) := (Finset.univ : Finset (Fin s)).image (fun k => e (i,k))
  have card (i : I) : (T i).card = s := by
    unfold T
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact congrArg Prod.snd (e.injective h)
  have dis (i j : I) (hn : i ≠ j) : Disjoint (T i) (T j) := by
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp h₂
    exact hn (congrArg Prod.fst (e.injective h.symm))
  let C : Copy A Q s := ⟨T,card,dis,fun i j ne x hx y hy => by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨?_,he (i,a) (j,b)⟩
    intro ht
    rcases hQ.2 i j ne with hh | hh
    · exact hh
    · exact (hA.2 _ _ ht (he (j,b) (i,a) hh)).elim⟩
  refine ⟨C,?_⟩
  intro x
  rw [Copy.mem_carrier]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp hi
    exact ⟨(i,k),he⟩
  · rintro ⟨⟨i,k⟩,rfl⟩
    exact ⟨i,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩

omit [Fintype W] in
/-- Literal PlusCopy agrees with an injective, arc-preserving embedding
    of the full pattern, with no requirement about absent arcs. -/
theorem plus_copy_iff_embedding (hA : Oriented A) (hQ : Tournament Q) :
    PlusCopy A Q s ↔
      ∃ e : ((I×Fin s) ⊕ Fin 2) ↪ W,
        ∀ x y, BlowupPlus Q s x y → A (e x) (e y) := by
  constructor
  · rintro ⟨C,u,v,huv,hu,hv⟩
    have ne : u ≠ v := fun h => hA.1 v (h ▸ huv)
    let e : ((I×Fin s) ⊕ Fin 2) → W := Sum.elim C.embed (fun k => if k=0 then u else v)
    have inj : Function.Injective e := by
      rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (C.embed.injective h)
      · fin_cases b
        · have hh : C.embed a = u := h
          exact (hu (hh ▸ C.embed_mem a)).elim
        · have hh : C.embed a = v := h
          exact (hv (hh ▸ C.embed_mem a)).elim
      · fin_cases a
        · have hh : C.embed b = u := h.symm
          exact (hu (hh ▸ C.embed_mem b)).elim
        · have hh : C.embed b = v := h.symm
          exact (hv (hh ▸ C.embed_mem b)).elim
      · fin_cases a <;> fin_cases b
        · rfl
        · exact (ne h).elim
        · exact (ne h.symm).elim
        · rfl
    refine ⟨⟨e,inj⟩,?_⟩
    rintro (a|a) (b|b) hab
    · change Q a.1 b.1 at hab
      have hne : a.1 ≠ b.1 := fun h => hQ.1.1 _ (h ▸ hab)
      exact (C.cross _ _ hne _ (C.point a.1 a.2).2 _ (C.point b.1 b.2).2).mpr hab
    · exact hab.elim
    · exact hab.elim
    · obtain ⟨rfl,rfl⟩ := hab
      exact huv
  · rintro ⟨f,hf⟩
    let e : I×Fin s ↪ W := ⟨fun a => f (Sum.inl a),fun _ _ h => Sum.inl.inj (f.injective h)⟩
    obtain ⟨C,hC⟩ := copy_as_embedded hA hQ e (fun x y h => hf (Sum.inl x) (Sum.inl y) h)
    refine ⟨C,f (Sum.inr 0),f (Sum.inr 1),hf _ _ ⟨rfl,rfl⟩,?_,?_⟩
    · intro h
      obtain ⟨p,hp⟩ := (hC _).mp h
      have he := f.injective hp
      cases he
    · intro h
      obtain ⟨p,hp⟩ := (hC _).mp h
      have he := f.injective hp
      cases he

end OrientedBlowup



namespace OrientedBlowup

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable {Q : I → I → Prop} {s : ℕ}

theorem linear_upper_at_order (hT : Tournament Q) (hs : 2 ≤ s)
    (hq : 2 ≤ Fintype.card I) (hn : Fintype.card I*s ≤ Fintype.card W) :
    ∃ B : W → W → Prop, Oriented B ∧ LiteralSat B Q s ∧
      (arcs B).card ≤ 2*(Fintype.card I*s)*Fintype.card W := by
  let t := Fintype.card W - Fintype.card I*s
  have heq : Fintype.card ((I×Fin s) ⊕ Fin t) = Fintype.card W := by
    simp [Fintype.card_sum,Fintype.card_prod,t]
    omega
  obtain ⟨B,hB,hS,hcnt⟩ := linear_upper_literal (X := Fin t) hT hs hq
  let e := Fintype.equivOfCardEq heq
  refine ⟨relabel e B,relabel_oriented e hB,relabel_sat e hS,?_⟩
  rw [relabel_count]
  exact heq ▸ hcnt

/-- Finite-order statement of the eventual exact value, or two-sided linear
    bounds. In the exact branch the first conjunct attains the claimed
    number of arcs, and the second is a lower bound for all competitors.
    This is given for an arbitrary finite ambient vertex type. -/
theorem classified_literal_saturation (hT : Tournament Q) (hp : IsPrime Q)
    (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (hn : 2*constSize I s+2 ≤ Fintype.card W)
    (hn' : (Fintype.card I+1)*s+2 ≤ Fintype.card W) :
    (HasCompletion Q →
      (∃ B : W → W → Prop, Oriented B ∧ LiteralSat B Q s ∧ (arcs B).card = constSize I s) ∧
      (∀ B : W → W → Prop, Oriented B → LiteralSat B Q s → constSize I s ≤ (arcs B).card)) ∧
    (¬ HasCompletion Q →
      (∃ B : W → W → Prop, Oriented B ∧ LiteralSat B Q s ∧
          (arcs B).card ≤ 2*(Fintype.card I*s)*Fintype.card W) ∧
      (∀ B : W → W → Prop, Oriented B → LiteralSat B Q s →
          Fintype.card W ≤ 2*(arcs B).card+1)) := by
  constructor
  · intro hc
    exact exact_at_order hT hp hs hq hc hn hn'
  · intro hc
    refine ⟨linear_upper_at_order hT hs (by omega) ?_,?_⟩
    · rw [Nat.add_mul,one_mul] at hn'
      omega
    · intro B hB hsB
      exact no_completion_linear_lower hB hT hp hs hq hsB hc

end OrientedBlowup
