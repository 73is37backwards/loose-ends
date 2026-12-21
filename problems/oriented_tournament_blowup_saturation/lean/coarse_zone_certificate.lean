module

public import problems.oriented_tournament_blowup_saturation.lean.scc_zone_existence
public import problems.oriented_tournament_blowup_saturation.lean.coarse_zone_directions

@[expose] public section

-- Replay after TournamentZones, StrongModuleQuotient, CoarseZoneDirections and SccZoneExistence.
namespace TournamentZones

open OrientedBlowup

variable {I : Type*} [Fintype I]

noncomputable def coarseLevel (Q : I → I → Prop) (x : I) := zoneLevel Q (sccLevel Q x)

abbrev HasZone (Q : I → I → Prop) := {l : ℕ // ∃ x, coarseLevel Q x = l}

abbrev ZoneMembers (Q : I → I → Prop) (z : HasZone Q) := {x // coarseLevel Q x = z.1}

noncomputable def zoneOf (Q : I → I → Prop) (x : I) : HasZone Q :=
  ⟨coarseLevel Q x, x, rfl⟩

theorem zoneOf_onto (Q : I → I → Prop) : Function.Surjective (zoneOf Q) :=
  fun z => ⟨Classical.choose z.2, Subtype.ext (Classical.choose_spec z.2)⟩

theorem coarseLevel_forward {Q : I → I → Prop} (hQ : Tournament Q) {x y : I}
    (h : coarseLevel Q x < coarseLevel Q y) : Q x y := by
  apply sccLevel_forward hQ
  by_contra hn
  exact (not_le_of_gt h) (zoneLevel_mono (Nat.le_of_not_gt hn))

structure ZonePacket (Q : I → I → Prop) (z : HasZone Q) where
  size : ℕ
  arc : Fin size → Fin size → Prop
  tournament : Tournament arc
  part : Partition (fun a b : ZoneMembers Q z => Q a.1 b.1) arc
  cyclic : zoneCyclic z.1 → 3 ≤ size ∧ Strong arc ∧ IsPrime arc
  acyclic : ¬zoneCyclic z.1 → size = 1

theorem zonePacket_exists {Q : I → I → Prop} (hQ : Tournament Q) (z : HasZone Q) :
    Nonempty (ZonePacket Q z) := by
  classical
  by_cases hc : zoneCyclic z.1
  · obtain ⟨r, hr⟩ := z.2
    have hcr : zoneCyclic (coarseLevel Q r) := by rwa [hr]
    have hc' : sccCyclic Q (sccLevel Q r) := zoneCyclic_iff.mp hcr
    have E : ({x | coarseLevel Q x = z.1} : Set I) = {x | sccLevel Q x = sccLevel Q r} := by
      ext x
      change zoneLevel Q (sccLevel Q x) = z.1 ↔ sccLevel Q x = sccLevel Q r
      rw [← hr]
      exact ⟨fun h => ((zoneLevel_eq_iff_of_cyclic hc').mp h.symm).symm,
        congrArg (zoneLevel Q)⟩
    obtain ⟨n, hn, P, t, st, hp, ⟨prt⟩⟩ := prime_sccLevel_quotient hQ hc'
    let e : ZoneMembers Q z ≃ {x | sccLevel Q x = sccLevel Q r} :=
      Set.equivOfEq E
    let hprt : Partition (fun a b : ZoneMembers Q z => Q a.1 b.1) P :=
      ⟨fun x => prt.label (e x), prt.onto.comp e.surjective, fun _ _ h => prt.cross _ _ h⟩
    exact ⟨⟨n, P, t, hprt, fun _ => ⟨hn, st, hp⟩, fun h => (h hc).elim⟩⟩
  · let arc : Fin 1 → Fin 1 → Prop := fun _ _ => False
    have tp : Tournament arc := ⟨⟨fun _ h => h, fun _ _ h => h.elim⟩,
      fun i j h => (h (Subsingleton.elim i j)).elim⟩
    let prt : Partition (fun a b : ZoneMembers Q z => Q a.1 b.1) arc :=
      ⟨fun _ => 0, fun i => ⟨⟨Classical.choose z.2, Classical.choose_spec z.2⟩,
        Subsingleton.elim _ i⟩, fun _ _ h => (h rfl).elim⟩
    exact ⟨⟨1, arc, tp, prt, fun h => (hc h).elim, fun _ => rfl⟩⟩

noncomputable def zonePacket {Q : I → I → Prop} (hQ : Tournament Q) (z : HasZone Q) :
    ZonePacket Q z := Classical.choice (zonePacket_exists hQ z)

abbrev CoarseType {Q : I → I → Prop} (hQ : Tournament Q) :=
  Σ z : HasZone Q, Fin (zonePacket hQ z).size

noncomputable def coarseLabel {Q : I → I → Prop} (hQ : Tournament Q) (x : I) : CoarseType hQ :=
  ⟨zoneOf Q x, (zonePacket hQ (zoneOf Q x)).part.label ⟨x, rfl⟩⟩

theorem coarseLabel_onto {Q : I → I → Prop} (hQ : Tournament Q) :
    Function.Surjective (coarseLabel hQ) := by
  rintro ⟨z, i⟩
  obtain ⟨⟨x, hx⟩, h⟩ := (zonePacket hQ z).part.onto i
  have E : zoneOf Q x = z := Subtype.ext hx
  subst z
  exact ⟨x, congrArg (Sigma.mk (zoneOf Q x)) h⟩

noncomputable def coarseArc {Q : I → I → Prop} (hQ : Tournament Q)
    (i j : CoarseType hQ) : Prop := by
  classical
  exact if e : i.1 = j.1 then (zonePacket hQ i.1).arc i.2 (e.symm ▸ j.2)
    else i.1.1 < j.1.1

theorem coarseArc_same {Q : I → I → Prop} (hQ : Tournament Q)
    (z : HasZone Q) (i j : Fin (zonePacket hQ z).size) :
    coarseArc hQ ⟨z, i⟩ ⟨z, j⟩ ↔ (zonePacket hQ z).arc i j := by
  classical
  simp [coarseArc]

theorem coarseArc_diff {Q : I → I → Prop} (hQ : Tournament Q)
    {i j : CoarseType hQ} (h : i.1.1 ≠ j.1.1) :
    coarseArc hQ i j ↔ i.1.1 < j.1.1 := by
  classical
  have h' : i.1 ≠ j.1 := fun e => h (congrArg Subtype.val e)
  simp [coarseArc, h']

theorem coarseLabel_level {Q : I → I → Prop} (hQ : Tournament Q) (x : I) :
    (coarseLabel hQ x).1.1 = coarseLevel Q x := rfl

theorem coarseArc_tournament {Q : I → I → Prop} (hQ : Tournament Q) :
    Tournament (coarseArc hQ) := by
  constructor
  · constructor
    · rintro ⟨z, i⟩ h
      exact (zonePacket hQ z).tournament.1.1 _ ((coarseArc_same hQ z i i).mp h)
    · rintro ⟨z, i⟩ ⟨w, j⟩ h k
      by_cases e : z.1 = w.1
      · have eql : z = w := Subtype.ext e
        subst w
        exact (zonePacket hQ z).tournament.1.2 _ _
          ((coarseArc_same hQ z i j).mp h) ((coarseArc_same hQ z j i).mp k)
      · exact (Nat.not_lt_of_ge ((coarseArc_diff hQ e).mp h).le)
          ((coarseArc_diff hQ (Ne.symm e)).mp k)
  · rintro ⟨z, i⟩ ⟨w, j⟩ h
    rcases Nat.lt_trichotomy z.1 w.1 with hlt | he | hgt
    · exact Or.inl ((coarseArc_diff hQ (ne_of_lt hlt)).mpr hlt)
    · have eql : z = w := Subtype.ext he
      subst w
      have ne : i ≠ j := fun e => h (congrArg (Sigma.mk z) e)
      rcases (zonePacket hQ z).tournament.2 _ _ ne with e | e
      · exact Or.inl ((coarseArc_same hQ z i j).mpr e)
      · exact Or.inr ((coarseArc_same hQ z j i).mpr e)
    · exact Or.inr ((coarseArc_diff hQ (ne_of_lt hgt)).mpr hgt)

theorem coarseLabel_eq_at {Q : I → I → Prop} (hQ : Tournament Q)
    (x : I) (z : HasZone Q) (h : coarseLevel Q x = z.1) :
    coarseLabel hQ x = ⟨z, (zonePacket hQ z).part.label ⟨x, h⟩⟩ := by
  obtain ⟨l, hl⟩ := z
  change coarseLevel Q x = l at h
  subst l
  rfl

noncomputable def coarsePartition {Q : I → I → Prop} (hQ : Tournament Q) :
    Partition Q (coarseArc hQ) where
  label := coarseLabel hQ
  onto := coarseLabel_onto hQ
  cross x y h := by
    rcases Nat.lt_trichotomy (coarseLevel Q x) (coarseLevel Q y) with lt | eq | gt
    · exact iff_of_true (coarseLevel_forward hQ lt) ((coarseArc_diff hQ (ne_of_lt lt)).mpr lt)
    · let z := zoneOf Q x
      let x' : ZoneMembers Q z := ⟨x, rfl⟩
      let y' : ZoneMembers Q z := ⟨y, eq.symm⟩
      let p := (zonePacket hQ z).part
      have ex : coarseLabel hQ x = ⟨z, p.label x'⟩ := rfl
      have ey : coarseLabel hQ y = ⟨z, p.label y'⟩ := coarseLabel_eq_at hQ y z eq.symm
      have hh : p.label x' ≠ p.label y' := fun er => h (ex.trans ((congrArg (Sigma.mk z) er).trans ey.symm))
      rw [ex, ey, coarseArc_same]
      exact p.cross x' y' hh
    · exact iff_of_false (hQ.1.2 y x (coarseLevel_forward hQ gt))
        (fun e => (Nat.not_lt_of_ge gt.le) ((coarseArc_diff hQ (ne_of_lt gt).symm).mp e))

theorem prime_separates_pair {n : ℕ} (hn : 3 ≤ n) {P : Fin n → Fin n → Prop}
    (t : Tournament P) (p : IsPrime P) {i j} (h : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ¬(P i k ↔ P j k) := by
  classical
  by_contra no
  push Not at no
  let S : Set (Fin n) := {i, j}
  have mod : IsModule P S := by
    intro k hk a ha b hb
    have k1 : k ≠ i := fun e => hk (e.symm ▸ (Or.inl rfl : i ∈ S))
    have k2 : k ≠ j := fun e => hk (e.symm ▸ (Or.inr rfl : j ∈ S))
    have nn := no k k1 k2
    have dual (a : Fin n) (ne : a ≠ k) : P k a ↔ ¬ P a k :=
      ⟨t.1.2 _ _, fun hh => (t.2 _ _ ne.symm).resolve_right hh⟩
    have same : P k i ↔ P k j := (dual i k1.symm).trans ((not_congr nn).trans (dual j k2.symm).symm)
    change a = i ∨ a = j at ha
    change b = i ∨ b = j at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Iff.rfl
    · exact same
    · exact same.symm
    · exact Iff.rfl
  rcases p S mod with hsub | hh
  · exact h (hsub (show i ∈ S from Or.inl rfl) (show j ∈ S from Or.inr rfl))
  · have eq : ({i,j} : Finset (Fin n)) = Finset.univ := by
      ext k
      simp only [Finset.mem_univ, iff_true]
      have ht : k ∈ S := hh.symm ▸ Set.mem_univ k
      exact Finset.mem_insert.mpr (ht.imp id Finset.mem_singleton.mpr)
    have cardeq := congrArg Finset.card eq
    simp [h] at cardeq
    omega

noncomputable def buildCoarseZoneDirections {Q : I → I → Prop} (hQ : Tournament Q) :
    CoarseZoneDirections (coarseArc hQ) where
  level i := i.1.1
  cyclic := zoneCyclic
  ordered i j h := ⟨(coarseArc_diff hQ (ne_of_lt h)).mpr h,
    fun k => (Nat.not_lt_of_ge h.le) ((coarseArc_diff hQ (ne_of_lt h).symm).mp k)⟩
  singleton := by
    rintro ⟨z, i⟩ ⟨w, j⟩ e hc
    have e' : z = w := Subtype.ext e
    subst w
    have e1 : (zonePacket hQ z).size = 1 := (zonePacket hQ z).acyclic hc
    have e2 : i = j := by omega
    exact congrArg (Sigma.mk z) e2
  separated := by
    rintro ⟨z, i⟩ ⟨w, j⟩ ne e hc
    have e' : z = w := Subtype.ext e
    subst w
    obtain ⟨hs, _, hp⟩ := (zonePacket hQ z).cyclic hc
    have ne' : i ≠ j := fun x => ne (congrArg (Sigma.mk z) x)
    obtain ⟨k, ki, kj, hk⟩ := prime_separates_pair hs (zonePacket hQ z).tournament hp ne'
    exact ⟨⟨z, k⟩, rfl, fun er => ki (Sigma.mk.inj_iff.mp er).2.eq,
      fun er => kj (Sigma.mk.inj_iff.mp er).2.eq,
      fun er => hk ((coarseArc_same hQ z i k).symm.trans (er.trans (coarseArc_same hQ z j k)))⟩
  mixed := by
    rintro ⟨z, i⟩ hc
    obtain ⟨hs, st, _⟩ := (zonePacket hQ z).cyclic hc
    let : Nontrivial (Fin (zonePacket hQ z).size) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    obtain ⟨a, b, na, nb, ia, nib⟩ := (zonePacket hQ z).tournament.mixed_of_strong st i
    exact ⟨⟨z, a⟩, ⟨z, b⟩, rfl, rfl, fun er => na (Sigma.mk.inj_iff.mp er.symm).2.eq,
      fun er => nb (Sigma.mk.inj_iff.mp er.symm).2.eq, (coarseArc_same hQ z i a).mpr ia,
      fun er => nib ((coarseArc_same hQ z i b).mp er)⟩
  between := by
    rintro ⟨z, i⟩ ⟨w, j⟩ lt hz hw
    obtain ⟨a, ha⟩ := z.2
    obtain ⟨b, hb⟩ := w.2
    have ll : coarseLevel Q a < coarseLevel Q b := by rwa [ha, hb]
    have hza : ¬ sccCyclic Q (sccLevel Q a) := fun h => hz (ha ▸ zoneCyclic_iff.mpr h)
    have hwb : ¬ sccCyclic Q (sccLevel Q b) := fun h => hw (hb ▸ zoneCyclic_iff.mpr h)
    obtain ⟨x, _, h1, h2⟩ := zoneLevel_between_acyclic ll hza hwb
    exact ⟨coarseLabel hQ x, ha ▸ h1, hb ▸ h2⟩

/-- The coarse type set is finite since every type is occupied. -/
@[instance_reducible] noncomputable def coarseFintype {Q : I → I → Prop} (hQ : Tournament Q) :
    Fintype (CoarseType hQ) := Fintype.ofSurjective (coarseLabel hQ) (coarseLabel_onto hQ)

theorem coarseType_card_ge_three {Q : I → I → Prop} (hQ : Tournament Q)
    (nt : ¬IsTrans I Q) :
    @Fintype.card (CoarseType hQ) (coarseFintype hQ) ≥ 3 := by
  classical
  let : Fintype (CoarseType hQ) := coarseFintype hQ
  obtain ⟨l, hl⟩ := exists_cyclic_scc_of_not_transitive hQ nt
  obtain ⟨x, hx⟩ := sccCyclic_realized hl
  let Z := buildCoarseZoneDirections hQ
  let i := coarseLabel hQ x
  have hc : Z.cyclic (Z.level i) := by
    change zoneCyclic (zoneLevel Q (sccLevel Q x))
    exact zoneCyclic_iff.mpr (hx.symm ▸ hl)
  obtain ⟨a, b, _, _, na, nb, ha, hb⟩ := Z.mixed i hc
  have ab : a ≠ b := fun e => hb (e ▸ ha)
  have hc := Finset.card_le_univ ({a, b, i} : Finset (CoarseType hQ))
  simpa [ab, na, nb] using hc

/-- Each coarse type avoids at least two fine vertices in a nontransitive base. -/
theorem coarseFibre_add_two_le {Q : I → I → Prop} (hQ : Tournament Q)
    (nt : ¬IsTrans I Q) (i : CoarseType hQ) :
    (indicesInZone (coarseLabel hQ) i).card + 2 ≤ Fintype.card I := by
  classical
  let : Fintype (CoarseType hQ) := coarseFintype hQ
  have card := coarseType_card_ge_three hQ nt
  let T := (Finset.univ : Finset (CoarseType hQ)).erase i
  have cT : 1 < T.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp cT
  have na := (Finset.mem_erase.mp ha).1
  have nb := (Finset.mem_erase.mp hb).1
  obtain ⟨x, hx⟩ := coarseLabel_onto hQ a
  obtain ⟨y, hy⟩ := coarseLabel_onto hQ b
  have nexy : x ≠ y := fun e => hab (hx.symm.trans ((congrArg (coarseLabel hQ) e).trans hy))
  let F := indicesInZone (coarseLabel hQ) i
  have nx : x ∉ F := by simpa [F, indicesInZone, hx] using na
  have ny : y ∉ F := by simpa [F, indicesInZone, hy] using nb
  have e : ({x,y} : Finset I) ⊆ Finset.univ \ F := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, nx⟩
    · have h' := Finset.mem_singleton.mp hv
      subst v
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ny⟩
  have hc := Finset.card_le_card e
  have sum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset I) F
  simp [nexy] at hc sum
  change F.card + 2 ≤ Fintype.card I
  omega

/-- Distinct fine vertices in the same realized zone are compared solely by
the local packet label. -/
theorem coarseLabel_eq_iff_at {Q : I → I → Prop} (hQ : Tournament Q)
    {x y : I} (z : HasZone Q) (hx : coarseLevel Q x = z.1) (hy : coarseLevel Q y = z.1) :
    coarseLabel hQ x = coarseLabel hQ y ↔
      (zonePacket hQ z).part.label ⟨x, hx⟩ = (zonePacket hQ z).part.label ⟨y, hy⟩ := by
  rw [coarseLabel_eq_at hQ x z hx, coarseLabel_eq_at hQ y z hy]
  exact ⟨fun h => (Sigma.mk.inj_iff.mp h).2.eq,
    fun h => congrArg (fun v => (⟨z, v⟩ : CoarseType hQ)) h⟩

theorem coarseLabel_eq_of_common_acyclic {Q : I → I → Prop} (hQ : Tournament Q)
    {x y : I} (e : coarseLevel Q x = coarseLevel Q y)
    (h : ¬zoneCyclic (coarseLevel Q x)) : coarseLabel hQ x = coarseLabel hQ y :=
  (buildCoarseZoneDirections hQ).singleton (coarseLabel hQ x) (coarseLabel hQ y) e h

theorem coarseLevel_cyclic_iff {Q : I → I → Prop} {x : I} :
    zoneCyclic (coarseLevel Q x) ↔ sccCyclic Q (sccLevel Q x) := zoneCyclic_iff

end TournamentZones

