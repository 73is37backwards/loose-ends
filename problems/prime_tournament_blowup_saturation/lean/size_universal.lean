module

public import problems.prime_tournament_blowup_saturation.lean.core

/-! Why the active core has exactly one more class, with no restriction relating q and s. -/

@[expose] public section

namespace OrientedBlowup

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

private noncomputable def Copy.uindex (C : Copy A Q s) (S : Finset V)
    (hS : S ⊆ C.carrier) (x : ↥S) : I :=
  Classical.choose (C.mem_carrier.mp (hS x.2))

omit [Fintype V] [DecidableEq I] in
private theorem Copy.uindex_mem (C : Copy A Q s) {S : Finset V}
    (hS : S ⊆ C.carrier) (x : ↥S) : x.1 ∈ C.part (C.uindex S hS x) :=
  Classical.choose_spec (C.mem_carrier.mp (hS x.2))

private noncomputable def Copy.uon (C : Copy A Q s) (S : Finset V)
    (hS : S ⊆ C.carrier) (hpart : ∀ i, ∃ x ∈ S, x ∈ C.part i) :
    Partition (fun x y : ↥S => A x.1 y.1) Q where
  label := C.uindex S hS
  onto i := by
    obtain ⟨x,hx,hxi⟩ := hpart i
    exact ⟨⟨x,hx⟩, C.unique_part (C.uindex_mem hS ⟨x,hx⟩) hxi⟩
  cross x y hne := C.cross _ _ hne _ (C.uindex_mem hS x) _ (C.uindex_mem hS y)

omit [Fintype V] in
private theorem Copy.uon_label_eq (C : Copy A Q s) {S : Finset V}
    (hS : S ⊆ C.carrier) (hpart : ∀ i, ∃ x ∈ S, x ∈ C.part i) (x y : ↥S) :
    (C.uon S hS hpart).label x = (C.uon S hS hpart).label y ↔ C.SamePart x.1 y.1 := by
  constructor
  · intro h
    change C.uindex S hS x = C.uindex S hS y at h
    exact ⟨_, C.uindex_mem hS x, h.symm ▸ C.uindex_mem hS y⟩
  · rintro ⟨i,hxi,hyi⟩
    exact (C.unique_part (C.uindex_mem hS x) hxi).trans
      (C.unique_part (C.uindex_mem hS y) hyi).symm

omit [Fintype V] in
theorem Copy.overlap_rigid_local (C D : Copy A Q s)
    (hp : IsPrime Q) (hm : MixedIncidence Q)
    (hC : ∀ i, ∃ a ∈ C.carrier ∩ D.carrier, a ∈ C.part i)
    (hD : ∀ i, ∃ a ∈ C.carrier ∩ D.carrier, a ∈ D.part i)
    {x y : V} (hxC : x ∈ C.carrier) (hxD : x ∈ D.carrier)
              (hyC : y ∈ C.carrier) (hyD : y ∈ D.carrier) :
    C.SamePart x y ↔ D.SamePart x y := by
  let S := C.carrier ∩ D.carrier
  let x' : ↥S := ⟨x,Finset.mem_inter.mpr ⟨hxC,hxD⟩⟩
  let y' : ↥S := ⟨y,Finset.mem_inter.mpr ⟨hyC,hyD⟩⟩
  let P := C.uon S Finset.inter_subset_left hC
  let R := D.uon S Finset.inter_subset_right hD
  have hh : P.label x' = P.label y' ↔ R.label x' = R.label y' := partition_rigid P R hp hm
  exact (C.uon_label_eq _ hC x' y').symm.trans (hh.trans (D.uon_label_eq _ hD x' y'))

omit [Fintype V] in
theorem Copy.replaces_local (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hp : IsPrime Q) (hm : MixedIncidence Q)
    (hC : ∀ j, ∃ a ∈ C.carrier ∩ D.carrier, a ∈ C.part j)
    (hD : ∀ j, ∃ a ∈ D.carrier ∩ C.carrier, a ∈ D.part j)
    {i : I} {b w a : V} (hb : b ∈ C.part i) (hd : b ∉ D.carrier)
    (hwC : w ∉ C.carrier) (hwD : w ∈ D.carrier)
    (haC : a ∈ C.part i) (haD : a ∈ D.carrier) :
    D.SamePart w a := by
  obtain ⟨k,hk⟩ := D.mem_carrier.mp hwD
  obtain ⟨v,hv,hvk⟩ := hD k
  obtain ⟨j,hvj⟩ := C.mem_carrier.mp (Finset.mem_inter.mp hv).2
  have eq : i = j := by
    by_contra hn
    have sub : C.part j ⊆ D.part k := by
      intro u hu
      have huD := C.kept_other_parts D h hQ hn hb hd hu
      have eq := (C.overlap_rigid_local D hp hm hC (fun i => by simpa [Finset.inter_comm] using hD i)
        (C.mem_carrier.mpr ⟨j,hu⟩) huD (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1).mp
          ⟨j,hu,hvj⟩
      obtain ⟨l,hul,hvl⟩ := eq
      rwa [D.unique_part hvl hvk] at hul
    have eq1 : C.part j = D.part k :=
      Finset.eq_of_subset_of_card_le sub (by rw [C.size j,D.size k])
    exact hwC (C.mem_carrier.mpr ⟨j,eq1.symm ▸ hk⟩)
  have eql := (C.overlap_rigid_local D hp hm hC (fun i => by simpa [Finset.inter_comm] using hD i)
    (C.mem_carrier.mpr ⟨i,haC⟩) haD (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1).mp
      ⟨i,haC,eq.symm ▸ hvj⟩
  obtain ⟨l,hal,hvl⟩ := eql
  exact ⟨k,hk,D.unique_part hvl hvk ▸ hal⟩

omit [Fintype V] [DecidableEq I] in
/-- Equal-sized copies lose the same number of vertices on either side. -/
theorem Copy.card_diff_comm (C D : Copy A Q s) :
    (C.carrier \ D.carrier).card = (D.carrier \ C.carrier).card := by
  have hc := Finset.card_sdiff_add_card_inter C.carrier D.carrier
  have hd := Finset.card_sdiff_add_card_inter D.carrier C.carrier
  rw [C.carrier_size] at hc
  rw [D.carrier_size,Finset.inter_comm] at hd
  omega

omit [Fintype V] [DecidableEq I] in
theorem Copy.overlap_each_local (C D : Copy A Q s)
    (hsmall : (C.carrier \ D.carrier).card < s) :
    ∀ i, ∃ x ∈ C.carrier ∩ D.carrier, x ∈ C.part i := by
  intro i
  by_contra h
  have sub : C.part i ⊆ C.carrier \ D.carrier := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨C.part_subset i hx,?_⟩
    intro hxD
    exact h ⟨x,Finset.mem_inter.mpr ⟨C.part_subset i hx,hxD⟩,hx⟩
  have hc := Finset.card_le_card sub
  rw [C.size i] at hc
  omega

def Copy.exchange (C D : Copy A Q s) : Finset V := D.carrier \ C.carrier

omit [Fintype V] [DecidableEq I] in
theorem Copy.exchange_mem (C D : Copy A Q s) {x : V} :
    x ∈ C.exchange D ↔ x ∈ D.carrier ∧ x ∉ C.carrier := Finset.mem_sdiff

omit [Fintype V] in
/-- All outside vertices of a second copy, if any, fit in one of its
    classes, since the base copy has independent complement. -/
theorem Copy.exchange_class (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) {w : V} (hw : w ∈ C.exchange D) :
    ∃ k, w ∈ D.part k ∧ C.exchange D ⊆ D.part k := by
  obtain ⟨hwD,hwC⟩ := (C.exchange_mem D).mp hw
  obtain ⟨k,hk⟩ := D.mem_carrier.mp hwD
  refine ⟨k,hk,?_⟩
  intro v hv
  obtain ⟨hvD,hvC⟩ := (C.exchange_mem D).mp hv
  obtain ⟨j,hj⟩ := D.mem_carrier.mp hvD
  by_cases e : k = j
  · exact e.symm ▸ hj
  · exact (h.outside C w hwC v hvC (D.adj_of_classes hQ e hk hj)).elim

omit [Fintype V] in
theorem Copy.exchange_bound (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) : (C.exchange D).card ≤ s := by
  classical
  by_cases hn : (C.exchange D).Nonempty
  · obtain ⟨w,hw⟩ := hn
    obtain ⟨k,hk,sub⟩ := C.exchange_class D h hQ hw
    exact (Finset.card_le_card sub).trans (D.size k).le
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

omit [Fintype V] in
theorem Copy.diff_one_class (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) {i : I} {b : V} (hb : b ∈ C.part i) (hd : b ∉ D.carrier) :
    C.carrier \ D.carrier ⊆ C.part i := by
  intro v hv
  obtain ⟨hvC,hvD⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨j,hj⟩ := C.mem_carrier.mp hvC
  by_cases e : i = j
  · exact e.symm ▸ hj
  · exact (hvD (C.kept_other_parts D h hQ e hb hd hj)).elim

omit [Fintype V] in
/-- A full exchange omits just one entire old class and is itself
    just one entire class of the second copy. -/
theorem Copy.full_exchange (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) {i : I} {b : V}
    (hb : b ∈ C.part i) (hd : b ∉ D.carrier) (hfull : (C.exchange D).card = s) :
    C.carrier \ D.carrier = C.part i ∧ ∃ k, C.exchange D = D.part k := by
  have hdif : (C.carrier \ D.carrier).card = s := (C.card_diff_comm D).trans hfull
  refine ⟨Finset.eq_of_subset_of_card_le (C.diff_one_class D h hQ hb hd)
    (by rw [C.size i,hdif]),?_⟩
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (hfull.symm ▸ hs)
  obtain ⟨k,_,sub⟩ := C.exchange_class D h hQ hw
  exact ⟨k,Finset.eq_of_subset_of_card_le sub (by rw [D.size k,hfull])⟩

omit [Fintype V] in
theorem Copy.full_adj_outside (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) {i : I} {b v w : V}
    (hb : b ∈ C.part i) (hd : b ∉ D.carrier) (hfull : (C.exchange D).card = s)
    (hw : w ∈ C.exchange D) (hvC : v ∈ C.carrier) (hv : v ∉ C.part i) : Adj A w v := by
  obtain ⟨horig,k,hnew⟩ := C.full_exchange D h hQ hs hb hd hfull
  have hvD : v ∈ D.carrier := by
    by_contra hn
    exact hv (horig ▸ Finset.mem_sdiff.mpr ⟨hvC,hn⟩)
  obtain ⟨j,hj⟩ := D.mem_carrier.mp hvD
  have ne : k ≠ j := by
    intro e
    have hh : v ∈ C.exchange D := hnew.symm ▸ (e.symm ▸ hj)
    exact (C.exchange_mem D).mp hh |>.2 hvC
  exact D.adj_of_classes hQ ne (hnew ▸ hw) hj

omit [Fintype V] in
theorem Copy.partial_direction (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hp : IsPrime Q) (hm : MixedIncidence Q)
    {i j : I} {b w v : V} (hb : b ∈ C.part i) (hd : b ∉ D.carrier)
    (ht : (C.exchange D).card < s) (hw : w ∈ C.exchange D)
    (hij : i ≠ j) (hv : v ∈ C.part j) :
    A w v ↔ Q i j := by
  have hC := C.overlap_each_local D (by rwa [C.card_diff_comm D])
  have hD := D.overlap_each_local C ht
  obtain ⟨a,ha,hai⟩ := hC i
  obtain ⟨hwD,hwC⟩ := (C.exchange_mem D).mp hw
  have hvD := C.kept_other_parts D h hQ hij hb hd hv
  have aD := (Finset.mem_inter.mp ha).2
  obtain ⟨k,hwk,hak⟩ := C.replaces_local D h hQ hp hm hC hD hb hd hwC hwD hai aD
  obtain ⟨l,hvl⟩ := D.mem_carrier.mp hvD
  have hkl : k ≠ l := by
    intro e
    have h' := (C.overlap_rigid_local D hp hm hC (fun i => by simpa [Finset.inter_comm] using hD i)
      (C.part_subset i hai) aD (C.part_subset j hv) hvD).mpr ⟨k,hak,e.symm ▸ hvl⟩
    obtain ⟨p,hap,hvp⟩ := h'
    exact hij ((C.unique_part hai hap).trans (C.unique_part hv hvp).symm)
  exact (D.cross k l hkl w hwk v hvl).trans
    ((D.cross k l hkl a hak v hvl).symm.trans (C.cross i j hij a hai v hv))

end OrientedBlowup

namespace OrientedBlowup

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

def Copy.FullAt (C : Copy A Q s) (w : V) (i : I) : Prop :=
  ∃ b ∈ C.part i, ∃ D : Copy A Q s,
    b ∉ D.carrier ∧ w ∈ C.exchange D ∧ (C.exchange D).card = s

omit [Fintype V] [DecidableEq I] in
theorem Copy.neighbor_in_avoid (C D : Copy A Q s) (h : CoreRules A Q s)
    {w b : V} (hw : w ∉ C.carrier) (hb : b ∉ D.carrier) (hedge : Adj A w b) :
    w ∈ C.exchange D := by
  refine (C.exchange_mem D).mpr ⟨?_,hw⟩
  by_contra hn
  exact h.outside D w hn b hb hedge

private theorem pair_distinguished (hT : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) {i j : I} (hij : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ¬ (Q i k ↔ Q j k) := by
  classical
  by_contra hn
  have ee (k : I) (hi : k ≠ i) (hj : k ≠ j) : Q k i ↔ Q k j := by
    have equiv : Q i k ↔ Q j k := by
      by_contra n
      exact hn ⟨k,hi,hj,n⟩
    have rev (a b : I) (h : a ≠ b) : Q b a ↔ ¬ Q a b :=
      ⟨fun e hh => hT.1.2 b a e hh,fun e => (hT.2 a b h).resolve_left e⟩
    exact (rev i k hi.symm).trans ((not_congr equiv).trans (rev j k hj.symm).symm)
  let M : Set I := {k | k=i ∨ k=j}
  have hw : IsModule Q M := by
    intro k hk a ha b hb
    have ki : k ≠ i := fun e => hk (Or.inl e)
    have kj : k ≠ j := fun e => hk (Or.inr e)
    have eh := ee k ki kj
    rcases (show a = i ∨ a = j from ha) with ha' | ha' <;>
      rcases (show b = i ∨ b = j from hb) with hb' | hb' <;>
      rw [ha',hb']
    · exact eh
    · exact eh.symm
  rcases hp M hw with h | h
  · exact hij (h (show i ∈ M from Or.inl rfl) (show j ∈ M from Or.inr rfl))
  · have sub : (Finset.univ : Finset I) ⊆ {i,j} := by
      intro k _
      have h' : k ∈ M := by rw [h]; trivial
      exact Finset.mem_insert.mpr (h'.elim Or.inl (fun eq => Or.inr (Finset.mem_singleton.mpr eq)))
    have hh := Finset.card_le_card sub
    rw [Finset.card_univ,show ({i,j} : Finset I).card = 2 from
      Finset.card_eq_two.mpr ⟨i,j,hij,rfl⟩] at hh
    omega

omit [Fintype V] in
/-- At least one incident avoidance card of each external vertex is full. -/
theorem Copy.each_outsider_full (C : Copy A Q s) (h : CoreRules A Q s)
    (hT : Tournament Q) (hp : IsPrime Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    {w : V} (hw : w ∉ C.carrier) : ∃ i, C.FullAt w i := by
  classical
  have hm := prime_mixed hp hq
  obtain ⟨b,hwb⟩ := h.active w
  have hbC : b ∈ C.carrier := by
    by_contra e
    exact h.outside C w hw b e hwb
  obtain ⟨i,hbi⟩ := C.mem_carrier.mp hbC
  have lo := h.degree_in_carrier_lower C hT.2 hw
  have hslt : s < degIn A C.carrier w := by
    have le := Nat.mul_le_mul_right s hq
    rw [show 3*s = s+s+s by omega] at le
    omega
  have hex : ∃ c ∈ C.carrier.filter (Adj A w), c ∉ C.part i := by
    by_contra hn
    have sub : C.carrier.filter (Adj A w) ⊆ C.part i := fun c h' =>
      not_not.mp (fun h => hn ⟨c,h',h⟩)
    have hh : degIn A C.carrier w ≤ s := (Finset.card_le_card sub).trans (C.size i).le
    omega
  obtain ⟨c,hc,hci⟩ := hex
  obtain ⟨hcC,hwc⟩ := Finset.mem_filter.mp hc
  obtain ⟨j,hcj⟩ := C.mem_carrier.mp hcC
  have hij : i ≠ j := fun eq => hci (eq.symm ▸ hcj)
  obtain ⟨D,hb⟩ := h.avoid b
  obtain ⟨E,hc⟩ := h.avoid c
  have wD := C.neighbor_in_avoid D h hw hb hwb
  have wE := C.neighbor_in_avoid E h hw hc hwc
  by_cases hfullD : (C.exchange D).card = s
  · exact ⟨i,b,hbi,D,hb,wD,hfullD⟩
  by_cases hfullE : (C.exchange E).card = s
  · exact ⟨j,c,hcj,E,hc,wE,hfullE⟩
  have ltD : (C.exchange D).card < s := lt_of_le_of_ne (C.exchange_bound D h hT.2) hfullD
  have ltE : (C.exchange E).card < s := lt_of_le_of_ne (C.exchange_bound E h hT.2) hfullE
  obtain ⟨k,ki,kj,hbad⟩ := pair_distinguished hT hp hq hij
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [C.size k]; omega : 0 < (C.part k).card)
  exact (hbad ((C.partial_direction D h hT.2 hp hm hbi hb ltD wD ki.symm ha).symm.trans
    (C.partial_direction E h hT.2 hp hm hcj hc ltE wE kj.symm ha))).elim

end OrientedBlowup

namespace OrientedBlowup

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

noncomputable def Copy.zeroDeficit (C : Copy A Q s) : Finset V := by
  classical
  exact C.carrierᶜ.filter (fun w => ∀ b ∈ C.carrier, Adj A w b)

noncomputable def Copy.classDeficit (C : Copy A Q s) (i : I) : Finset V := by
  classical
  exact C.carrierᶜ.filter (fun w => ∃ b ∈ C.part i, ¬ Adj A w b)

omit [DecidableEq I] in
theorem Copy.mem_zeroDeficit (C : Copy A Q s) {w : V} :
    w ∈ C.zeroDeficit ↔ w ∉ C.carrier ∧ ∀ b ∈ C.carrier, Adj A w b := by
  classical
  simp [Copy.zeroDeficit]

omit [DecidableEq I] in
theorem Copy.mem_classDeficit (C : Copy A Q s) (i : I) {w : V} :
    w ∈ C.classDeficit i ↔ w ∉ C.carrier ∧ ∃ b ∈ C.part i, ¬ Adj A w b := by
  classical
  simp [Copy.classDeficit]

theorem Copy.fullAt_unique_deficit (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) {w : V} {i j : I}
    (hw : w ∈ C.classDeficit i) (hfull : C.FullAt w j) : i = j := by
  obtain ⟨_,v,hvi,hn⟩ := (C.mem_classDeficit i).mp hw
  obtain ⟨b,hb,D,hd,hwD,hf⟩ := hfull
  by_contra e
  have hv : v ∉ C.part j := fun hv => e (C.unique_part hvi hv)
  exact hn (C.full_adj_outside D h hQ hs hb hd hf hwD (C.part_subset i hvi) hv)

omit [DecidableEq I] in
theorem Copy.classDeficit_ne_zero (C : Copy A Q s) {i : I} {w : V}
    (hw : w ∈ C.classDeficit i) : w ∉ C.zeroDeficit := by
  intro hz
  obtain ⟨_,b,hb,hnb⟩ := (C.mem_classDeficit i).mp hw
  exact hnb ((C.mem_zeroDeficit.mp hz).2 b (C.part_subset i hb))

theorem Copy.classDeficit_disjoint (C : Copy A Q s) (h : CoreRules A Q s)
    (hT : Tournament Q) (hp : IsPrime Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    {i j : I} (hne : i ≠ j) : Disjoint (C.classDeficit i) (C.classDeficit j) := by
  rw [Finset.disjoint_left]
  intro w hi hj
  obtain ⟨k,hk⟩ := C.each_outsider_full h hT hp hs hq ((C.mem_classDeficit i).mp hi).1
  exact hne ((C.fullAt_unique_deficit h hT.2 (by omega) hi hk).trans
    (C.fullAt_unique_deficit h hT.2 (by omega) hj hk).symm)

theorem Copy.full_exchange_deficit (C D : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) {i : I} {b : V}
    (hb : b ∈ C.part i) (hd : b ∉ D.carrier) (hf : (C.exchange D).card = s) :
    C.exchange D ⊆ C.zeroDeficit ∪ C.classDeficit i := by
  classical
  intro w hw
  have hwC := ((C.exchange_mem D).mp hw).2
  by_cases hz : w ∈ C.zeroDeficit
  · exact Finset.mem_union.mpr (Or.inl hz)
  · apply Finset.mem_union.mpr
    right
    apply (C.mem_classDeficit i).mpr
    refine ⟨hwC,?_⟩
    by_contra hn
    apply hz
    refine C.mem_zeroDeficit.mpr ⟨hwC,?_⟩
    intro v hv
    by_cases hvi : v ∈ C.part i
    · exact not_not.mp (fun h => hn ⟨v,hvi,h⟩)
    · exact C.full_adj_outside D h hQ hs hb hd hf hw hv hvi

theorem Copy.deficit_nonempty (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) (ht : s < C.carrierᶜ.card) (i : I) :
    (C.classDeficit i).Nonempty := by
  classical
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (C.part i).card by rwa [C.size i])
  by_contra hno
  have help : C.carrierᶜ ⊆ C.carrierᶜ.filter (Adj A b) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨hw,?_⟩
    by_contra hn
    exact hno ⟨w,(C.mem_classDeficit i).mpr
      ⟨Finset.mem_compl.mp hw,b,hb,fun h => hn h.symm⟩⟩
  have hi := Finset.card_le_card help
  change C.carrierᶜ.card ≤ degIn A C.carrierᶜ b at hi
  have ub := h.degree_outside_upper C hQ hs (C.part_subset i hb)
  omega

theorem Copy.deficits_lower (C : Copy A Q s) (h : CoreRules A Q s)
    (hT : Tournament Q) (hp : IsPrime Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (ht : s < C.carrierᶜ.card) :
    Fintype.card I*s ≤ C.carrierᶜ.card + (Fintype.card I-1)*C.zeroDeficit.card := by
  classical
  have hs₀ : 0 < s := by omega
  have each (i : I) : s ≤ C.zeroDeficit.card + (C.classDeficit i).card := by
    obtain ⟨w,hw⟩ := C.deficit_nonempty h hT.2 hs₀ ht i
    obtain ⟨j,hj⟩ := C.each_outsider_full h hT hp hs hq ((C.mem_classDeficit i).mp hw).1
    have e := C.fullAt_unique_deficit h hT.2 hs₀ hw hj
    subst j
    obtain ⟨b,hb,D,hd,hwD,hf⟩ := hj
    have le := (Finset.card_le_card (C.full_exchange_deficit D h hT.2 hs₀ hb hd hf)).trans
      (Finset.card_union_le _ _)
    rwa [hf] at le
  have hdis : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint C.classDeficit := by
    intro i hi j hj hne
    exact C.classDeficit_disjoint h hT hp hs hq hne
  have hsub : (Finset.univ : Finset I).biUnion C.classDeficit ⊆ C.carrierᶜ \ C.zeroDeficit := by
    intro w hw
    obtain ⟨i,hi,hw⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr ((C.mem_classDeficit i).mp hw).1,
      C.classDeficit_ne_zero hw⟩
  have hz : C.zeroDeficit ⊆ C.carrierᶜ := fun x hx =>
    Finset.mem_compl.mpr (C.mem_zeroDeficit.mp hx).1
  have all := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis,Finset.card_sdiff_of_subset hz] at all
  have low : (∑ i : I, s) ≤ ∑ i : I, (C.zeroDeficit.card + (C.classDeficit i).card) :=
    Finset.sum_le_sum (fun i _ => each i)
  rw [Finset.sum_add_distrib] at low
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at low
  have hzle := Finset.card_le_card hz
  have qpos : 0 < Fintype.card I := by omega
  have alg : (Fintype.card I-1)*C.zeroDeficit.card + C.zeroDeficit.card =
      Fintype.card I*C.zeroDeficit.card := by
    rw [← Nat.succ_mul, show (Fintype.card I-1).succ = Fintype.card I by omega]
  omega

/-- Full neighbors have an s-sized surplus in the degree budget. -/
theorem Copy.deficit_budget (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0<s) (hq : 0 < Fintype.card I) :
    C.carrierᶜ.card*(Fintype.card I-1)+C.zeroDeficit.card ≤ Fintype.card I*s := by
  classical
  let W := C.carrierᶜ
  let Z := C.zeroDeficit
  let q := Fintype.card I
  have hzsub : Z ⊆ W := fun x hx => Finset.mem_compl.mpr (C.mem_zeroDeficit.mp hx).1
  have each (w : V) (hw : w ∈ W) :
      (q*s-s) + (if w∈Z then s else 0) ≤ degIn A C.carrier w := by
    by_cases hz : w ∈ Z
    · have eq : degIn A C.carrier w = q*s := by
        unfold degIn
        rw [Finset.filter_eq_self.mpr (C.mem_zeroDeficit.mp hz).2, C.carrier_size]
      have hh : s ≤ q*s := by
        have le := Nat.mul_le_mul_right s (show 1≤ q by omega)
        simpa using le
      rw [show (if w ∈ Z then s else 0) = s by simp [hz], eq]
      omega
    · rw [show (if w ∈ Z then s else 0) = 0 by simp [hz], add_zero]
      exact h.degree_in_carrier_lower C hQ (Finset.mem_compl.mp hw)
  have sumlo : (∑ w ∈ W, ((q*s-s)+(if w∈Z then s else 0))) ≤
      ∑ w ∈ W, degIn A C.carrier w :=
    Finset.sum_le_sum (fun w hw => each w hw)
  have sumhi : (∑ b ∈ C.carrier, degIn A W b) ≤ ∑ b ∈ C.carrier, s :=
    Finset.sum_le_sum (fun b hb => h.degree_outside_upper C hQ hs hb)
  rw [sum_degIn_comm] at sumlo
  have bound := sumlo.trans sumhi
  rw [Finset.sum_add_distrib] at bound
  have fz : W.filter (fun w => w∈Z) = Z := by
    ext x; exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hzsub h,h⟩⟩
  have eqSum : (∑ w ∈ W, if w∈Z then s else 0) = Z.card*s := by
    rw [← Finset.sum_filter,fz]
    simp
  rw [eqSum] at bound
  simp only [Finset.sum_const,smul_eq_mul,C.carrier_size] at bound
  rw [show q*s-s=(q-1)*s from by rw [Nat.sub_mul];simp,← Nat.mul_assoc,
    ← Nat.add_mul] at bound
  exact Nat.le_of_mul_le_mul_right bound hs

theorem core_size_universal (C : Copy A Q s) (h : CoreRules A Q s)
    (hT : Tournament Q) (hp : IsPrime Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I) :
    Fintype.card V = (Fintype.card I+1)*s := by
  classical
  have hlo := core_lower C h (Fintype.card_pos_iff.mp (by omega)) hT.2 hp
    (prime_mixed hp hq) (by omega)
  let t := C.carrierᶜ.card
  let z := C.zeroDeficit.card
  let q := Fintype.card I
  have ht : t = Fintype.card V-q*s := by simp [t,q,Finset.card_compl,C.carrier_size]
  have low : s ≤ t := ht.symm ▸ hlo
  have zle : z ≤ t := Finset.card_le_card (fun x hx =>
    Finset.mem_compl.mpr (C.mem_zeroDeficit.mp hx).1)
  have upper : t ≤ s := by
    by_contra hn
    have hlt : s < t := by omega
    have budget : t*(q-1)+z ≤ q*s := C.deficit_budget h hT.2 (by omega) (by omega)
    have deficit : q*s ≤ t+(q-1)*z := C.deficits_lower h hT hp hs hq hlt
    let a := q-2
    have ae : q-1 = a+1 := by omega
    have ap : 0 < a := by omega
    rw [ae,Nat.mul_add,Nat.mul_one] at budget
    rw [ae,Nat.add_mul,one_mul] at deficit
    have taz : t*a ≤ a*z := by omega
    rw [Nat.mul_comm t a] at taz
    have tz := Nat.le_of_mul_le_mul_left taz ap
    have e : z = t := Nat.le_antisymm zle tz
    have tq : t*q ≤ q*s := by
      have raw := C.deficit_budget h hT.2 (by omega) (show 0<q by omega)
      change t*(q-1)+z ≤ q*s at raw
      calc
        t*q = t*((q-1)+1) := by rw [show q-1+1=q by omega]
        _ = t*(q-1)+z := by rw [Nat.mul_add,Nat.mul_one,e]
        _ ≤ q*s := raw
    rw [Nat.mul_comm q s] at tq
    exact hn (Nat.le_of_mul_le_mul_right tq (show 0<q by omega))
  have card : C.carrier.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [C.carrier_size] at card
  rw [Nat.add_mul,one_mul]
  change q*s ≤ Fintype.card V at card
  change Fintype.card V = q*s+s
  omega

end OrientedBlowup
