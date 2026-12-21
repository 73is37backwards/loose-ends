module

public import problems.prime_tournament_blowup_saturation.lean.size_universal

/-! A bridge from coarse overlap alignment to the existence of a full card. -/

@[expose] public section

namespace OrientedBlowup

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

noncomputable def Copy.coarseSet (C : Copy A Q s) (f : I → J) (j : J) : Finset V := by
  classical
  exact C.carrier.filter (fun x => ∃ k, f k = j ∧ x ∈ C.part k)

omit [Fintype V] [DecidableEq I] in
theorem Copy.mem_coarseSet (C : Copy A Q s) {f : I → J} {j : J} {x : V} :
    x ∈ C.coarseSet f j ↔ ∃ k, f k = j ∧ x ∈ C.part k := by
  classical
  unfold Copy.coarseSet
  rw [Finset.mem_filter]
  exact ⟨And.right, fun ⟨k,hk,hx⟩ => ⟨C.part_subset k hx, k,hk,hx⟩⟩

omit [Fintype V] [DecidableEq I] in
theorem Copy.coarseSet_card [DecidableEq J] (C : Copy A Q s) (f : I → J) (j : J) :
    (C.coarseSet f j).card = (Finset.univ.filter (fun k : I => f k = j)).card * s := by
  classical
  let G := Finset.univ.filter (fun k : I => f k = j)
  have he : C.coarseSet f j = G.biUnion C.part := by
    ext x
    simp [Copy.mem_coarseSet, G]
  rw [he,Finset.card_biUnion]
  · exact Finset.sum_const_nat (fun k _ => C.size k)
  · intro i hi k hk hi'
    exact C.disjoint i k hi'

def Copy.CoarseAgreement (C D : Copy A Q s) (f : I → J) : Prop :=
  ∀ {i j k l : I} {x y : V}, x ∈ C.part i → x ∈ D.part j → y ∈ C.part k → y ∈ D.part l →
    (f i = f k ↔ f j = f l)

omit [Fintype V] [DecidableEq I] in
theorem Copy.partial_direction_of_agreement [DecidableEq J] (C D : Copy A Q s)
    (h : CoreRules A Q s) (hQ : Complete Q) (f : I → J) (P : J → J → Prop)
    (coarse : ∀ i j, f i ≠ f j → (Q i j ↔ P (f i) (f j)))
    (rigid : C.CoarseAgreement D f)
    {i k : I} {b w a : V} (hb : b ∈ C.part i) (hd : b ∉ D.carrier)
    (ht : (C.exchange D).card < s) (hw : w ∈ C.exchange D)
    (hi : f i ≠ f k) (ha : a ∈ C.part k) : A w a ↔ P (f i) (f k) := by
  classical
  obtain ⟨hwD,hwC⟩ := (C.exchange_mem D).mp hw
  obtain ⟨j,hj⟩ := D.mem_carrier.mp hwD
  obtain ⟨v,hv,hvj⟩ := D.overlap_each_local C ht j
  obtain ⟨hvD,hvC⟩ := Finset.mem_inter.mp hv
  obtain ⟨p,hvp⟩ := C.mem_carrier.mp hvC
  have typ : f p = f i := by
    by_contra e
    let B := C.coarseSet f (f p)
    let T := D.coarseSet f (f j)
    have sub : B ⊆ T := by
      intro x hx
      obtain ⟨r,er,hxr⟩ := C.mem_coarseSet.mp hx
      have nr : i ≠ r := fun nr => e (er.symm.trans (congrArg f nr).symm)
      have hd' := C.kept_other_parts D h hQ nr hb hd hxr
      obtain ⟨u,hxu⟩ := D.mem_carrier.mp hd'
      exact D.mem_coarseSet.mpr ⟨u,(rigid hxr hxu hvp hvj).mp er,hxu⟩
    have remain : T \ B ⊆ C.exchange D := by
      intro x hx
      obtain ⟨hxT,hxB⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨u,eu,hxu⟩ := D.mem_coarseSet.mp hxT
      exact (C.exchange_mem D).mpr ⟨D.part_subset u hxu,fun hxC => by
        obtain ⟨r,hxr⟩ := C.mem_carrier.mp hxC
        exact hxB (C.mem_coarseSet.mpr ⟨r,(rigid hxr hxu hvp hvj).mpr eu,hxr⟩)⟩
    have hwT : w ∈ T := D.mem_coarseSet.mpr ⟨j,rfl,hj⟩
    have hwB : w ∉ B := fun he => by
      obtain ⟨r,_,hwr⟩ := C.mem_coarseSet.mp he
      exact hwC (C.part_subset r hwr)
    have strict : B.card < T.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨sub,fun eq => hwB (eq.symm ▸ hwT)⟩)
    have gap : T.card - B.card < s := by
      have hx := (Finset.card_le_card remain).trans_lt ht
      rwa [Finset.card_sdiff_of_subset sub] at hx
    dsimp [B,T] at strict gap
    rw [C.coarseSet_card,D.coarseSet_card] at strict
    rw [C.coarseSet_card,D.coarseSet_card,← Nat.sub_mul] at gap
    have hpos : 0 < (Finset.univ.filter (fun u : I => f u = f j)).card -
        (Finset.univ.filter (fun u : I => f u = f p)).card :=
      Nat.sub_pos_of_lt (Nat.lt_of_mul_lt_mul_right strict)
    have bound := Nat.mul_le_mul_right s (show 1 ≤ _ from hpos)
    rw [Nat.one_mul] at bound
    exact (not_lt_of_ge bound) gap
  have hik : i ≠ k := fun e => hi (congrArg f e)
  have haD := C.kept_other_parts D h hQ hik hb hd ha
  obtain ⟨l,hal⟩ := D.mem_carrier.mp haD
  have hpk : f p ≠ f k := by simpa only [typ] using hi
  have hjl : f j ≠ f l := fun e => hpk ((rigid hvp hvj ha hal).mpr e)
  have h1 := (D.cross j l (fun e => hjl (congrArg f e)) w hj a hal).trans (coarse j l hjl)
  have h2 := (D.cross j l (fun e => hjl (congrArg f e)) v hvj a hal).trans (coarse j l hjl)
  have h3 := (C.cross p k (fun e => hpk (congrArg f e)) v hvp a ha).trans (coarse p k hpk)
  exact h1.trans (h2.symm.trans (by simpa only [typ] using h3))

omit [Fintype V] in
/-- One of the cards must be full if partial-card directions respect
    sufficiently small, pairwise distinguished coarse types. -/
theorem Copy.each_outsider_full_of_coarse (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) (f : I → J) (P : J → J → Prop)
    (cap : ∀ i, (C.coarseSet f (f i)).card < Fintype.card I * s - s)
    (sep : ∀ i j, f i ≠ f j → ∃ k, f k ≠ f i ∧ f k ≠ f j ∧
      ¬ (P (f i) (f k) ↔ P (f j) (f k)))
    (direction : ∀ (D : Copy A Q s) {i k : I} {b w a : V},
      b ∈ C.part i → b ∉ D.carrier → (C.exchange D).card < s →
      w ∈ C.exchange D → f i ≠ f k → a ∈ C.part k → (A w a ↔ P (f i) (f k)))
    {w : V} (hw : w ∉ C.carrier) : ∃ i, C.FullAt w i := by
  classical
  obtain ⟨b,hwb⟩ := h.active w
  have hbC : b ∈ C.carrier := by
    by_contra e
    exact h.outside C w hw b e hwb
  obtain ⟨i,hbi⟩ := C.mem_carrier.mp hbC
  have lo := h.degree_in_carrier_lower C hQ hw
  have hex : ∃ c ∈ C.carrier.filter (Adj A w), c ∉ C.coarseSet f (f i) := by
    by_contra hn
    have sub : C.carrier.filter (Adj A w) ⊆ C.coarseSet f (f i) := fun c h' =>
      not_not.mp (fun h => hn ⟨c,h',h⟩)
    have hh : degIn A C.carrier w ≤ (C.coarseSet f (f i)).card :=
      Finset.card_le_card sub
    exact (not_lt_of_ge (lo.trans hh)) (cap i)
  obtain ⟨c,hc,hci⟩ := hex
  obtain ⟨hcC,hwc⟩ := Finset.mem_filter.mp hc
  obtain ⟨j,hcj⟩ := C.mem_carrier.mp hcC
  have hij : f i ≠ f j := fun eq => hci ((C.mem_coarseSet).mpr ⟨j,eq.symm,hcj⟩)
  obtain ⟨D,hb⟩ := h.avoid b
  obtain ⟨E,hc⟩ := h.avoid c
  have wD := C.neighbor_in_avoid D h hw hb hwb
  have wE := C.neighbor_in_avoid E h hw hc hwc
  by_cases hfullD : (C.exchange D).card = s
  · exact ⟨i,b,hbi,D,hb,wD,hfullD⟩
  by_cases hfullE : (C.exchange E).card = s
  · exact ⟨j,c,hcj,E,hc,wE,hfullE⟩
  have ltD : (C.exchange D).card < s := lt_of_le_of_ne (C.exchange_bound D h hQ) hfullD
  have ltE : (C.exchange E).card < s := lt_of_le_of_ne (C.exchange_bound E h hQ) hfullE
  obtain ⟨k,ki,kj,hbad⟩ := sep i j hij
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by simpa [C.size k] using hs : 0 < (C.part k).card)
  exact (hbad ((direction D hbi hb ltD wD ki.symm ha).symm.trans
    (direction E hcj hc ltE wE kj.symm ha))).elim

theorem core_size_of_coarse [DecidableEq J] (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) (hq : 2 ≤ Fintype.card I)
    (f : I → J) (P : J → J → Prop)
    (cap : ∀ i, (Finset.univ.filter (fun k : I => f k = f i)).card ≤ Fintype.card I - 2)
    (sep : ∀ i j, f i ≠ f j → ∃ k, f k ≠ f i ∧ f k ≠ f j ∧
      ¬ (P (f i) (f k) ↔ P (f j) (f k)))
    (direction : ∀ (D : Copy A Q s) {i k : I} {b w a : V},
      b ∈ C.part i → b ∉ D.carrier → (C.exchange D).card < s →
      w ∈ C.exchange D → f i ≠ f k → a ∈ C.part k → (A w a ↔ P (f i) (f k)))
    (hu : C.carrierᶜ.card ≤ s) : Fintype.card V = (Fintype.card I + 1) * s := by
  classical
  have cap' (i : I) : (C.coarseSet f (f i)).card < Fintype.card I * s - s := by
    have le := (C.coarseSet_card f (f i)).le.trans (Nat.mul_le_mul_right s (cap i))
    have lt : Fintype.card I - 2 < Fintype.card I - 1 := by omega
    exact le.trans_lt (by
      have m := Nat.mul_lt_mul_of_pos_right lt hs
      have eq : (Fintype.card I - 1) * s = Fintype.card I * s - s := by
        rw [Nat.sub_mul,Nat.one_mul]
      exact eq ▸ m)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa [C.size i] using hs : 0 < (C.part i).card)
  obtain ⟨D,hd⟩ := h.avoid x
  have vlarge := Finset.card_lt_univ_of_notMem hd
  rw [D.carrier_size] at vlarge
  obtain ⟨w,hw⟩ : ∃ w, w ∈ C.carrierᶜ := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl, C.carrier_size]
    omega
  obtain ⟨j,b,hbj,E,hbe,hwe,full⟩ :=
    C.each_outsider_full_of_coarse h hQ hs f P cap' sep direction (Finset.mem_compl.mp hw)
  have big : s ≤ C.carrierᶜ.card := by
    have bound : (C.exchange E).card ≤ C.carrierᶜ.card :=
      Finset.card_le_card (fun y hy => Finset.mem_compl.mpr ((C.exchange_mem E).mp hy).2)
    simpa only [full] using bound
  rw [Finset.card_compl,C.carrier_size] at hu big
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The nontransitive reduction can use alignment of coarse types on the
    overlap, without any requirement that fine parts stay aligned. -/
theorem core_size_of_agreement [DecidableEq J] (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hs : 0 < s) (hq : 2 ≤ Fintype.card I)
    (f : I → J) (P : J → J → Prop)
    (cap : ∀ i, (Finset.univ.filter (fun k : I => f k = f i)).card ≤ Fintype.card I - 2)
    (sep : ∀ i j, f i ≠ f j → ∃ k, f k ≠ f i ∧ f k ≠ f j ∧
      ¬ (P (f i) (f k) ↔ P (f j) (f k)))
    (coarse : ∀ i j, f i ≠ f j → (Q i j ↔ P (f i) (f j)))
    (agree : ∀ (D : Copy A Q s), (C.exchange D).card < s → C.CoarseAgreement D f)
    (hu : C.carrierᶜ.card ≤ s) : Fintype.card V = (Fintype.card I + 1) * s := by
  refine core_size_of_coarse C h hQ hs hq f P cap sep ?_ hu
  intro D i k b w a hb hd ht hw hi ha
  exact C.partial_direction_of_agreement D h hQ f P coarse (agree D ht) hb hd ht hw hi ha

end OrientedBlowup
