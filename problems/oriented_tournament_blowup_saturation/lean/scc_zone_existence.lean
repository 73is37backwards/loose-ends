module

public import problems.oriented_tournament_blowup_saturation.lean.tournament_zones
public import problems.oriented_tournament_blowup_saturation.lean.strong_module_quotient

@[expose] public section

-- Independently replayed by appending to TournamentZones and StrongModuleQuotient.
namespace TournamentZones

open OrientedBlowup

variable {I : Type*}

theorem tournament_reach_total {Q : I → I → Prop} (hQ : Tournament Q)
    (x y : I) : Reach Q x y ∨ Reach Q y x := by
  by_cases e : x = y
  · subst y
    exact Or.inl .refl
  · rcases hQ.2 x y e with h | h
    · exact Or.inl (.single h)
    · exact Or.inr (.single h)

theorem sameSCC_of_distinct_cross_paths {Q : I → I → Prop} {x y : I}
    (h : Reach Q x y) (hn : ¬ SameSCC Q x y) : ¬ Reach Q y x :=
  fun k => hn ⟨h, k⟩

noncomputable def strictPredecessors [Fintype I] (Q : I → I → Prop) (x : I) : Finset I := by
  classical
  exact Finset.univ.filter (fun y => ¬ Reach Q x y)

/-- Number of vertices strictly preceding this SCC, hence ordered by SCC. -/
noncomputable def sccLevel [Fintype I] (Q : I → I → Prop) (x : I) : ℕ :=
  (strictPredecessors Q x).card

theorem mem_strictPredecessors [Fintype I] {Q : I → I → Prop} {x u : I} :
    u ∈ strictPredecessors Q x ↔ ¬ Reach Q x u := by
  classical
  simp [strictPredecessors]

theorem strictPredecessors_mono [Fintype I] {Q : I → I → Prop} {x y : I}
    (h : Reach Q x y) : strictPredecessors Q x ⊆ strictPredecessors Q y := by
  intro u hu
  exact mem_strictPredecessors.mpr (fun k => mem_strictPredecessors.mp hu (h.trans k))

theorem sccLevel_mono [Fintype I] {Q : I → I → Prop} {x y : I}
    (h : Reach Q x y) : sccLevel Q x ≤ sccLevel Q y :=
  Finset.card_le_card (strictPredecessors_mono h)

theorem sccLevel_lt_of_reach_not_reverse [Fintype I] {Q : I → I → Prop} {x y : I}
    (h : Reach Q x y) (k : ¬ Reach Q y x) : sccLevel Q x < sccLevel Q y := by
  have ht := strictPredecessors_mono h
  have he : ¬ (strictPredecessors Q y ⊆ strictPredecessors Q x) := by
    intro hsub
    exact (mem_strictPredecessors.mp (hsub (mem_strictPredecessors.mpr k))) .refl
  exact Finset.card_lt_card (lt_of_le_not_ge ht he)

theorem sccLevel_eq_iff [Fintype I] {Q : I → I → Prop} (hQ : Tournament Q) {x y : I} :
    sccLevel Q x = sccLevel Q y ↔ SameSCC Q x y := by
  constructor
  · intro e
    rcases tournament_reach_total hQ x y with h | h
    · exact ⟨h, by by_contra k; exact (ne_of_lt (sccLevel_lt_of_reach_not_reverse h k)) e⟩
    · exact ⟨by by_contra k; exact (ne_of_lt (sccLevel_lt_of_reach_not_reverse h k)) e.symm, h⟩
  · intro h
    exact Nat.le_antisymm (sccLevel_mono h.1) (sccLevel_mono h.2)

/-- Between different SCC levels all arcs go from the smaller level to the larger. -/
theorem sccLevel_forward [Fintype I] {Q : I → I → Prop} (hQ : Tournament Q) {x y : I}
    (h : sccLevel Q x < sccLevel Q y) : Q x y := by
  have ne : x ≠ y := fun e => (ne_of_lt h) (congrArg (sccLevel Q) e)
  exact (hQ.2 x y ne).resolve_right (fun k => (not_le_of_gt h) (sccLevel_mono (.single k)))

theorem sccLevel_fibre [Fintype I] {Q : I → I → Prop} (hQ : Tournament Q) (x : I) :
    {y | sccLevel Q y = sccLevel Q x} = component Q x := by
  ext y
  exact (sccLevel_eq_iff hQ).trans ⟨(sameSCC_equivalence Q).symm, (sameSCC_equivalence Q).symm⟩

theorem reach_inside_scc {Q : I → I → Prop} {z x y : I} (p : Reach Q x y)
    (hx : x ∈ component Q z) (hy : y ∈ component Q z) :
    Reach (Restrict Q (component Q z)) x y := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
    have ha : a ∈ component Q z := ⟨hx.1.trans p, (Relation.ReflTransGen.single hab).trans hy.2⟩
    exact (ih ha).tail ⟨ha, hy, hab⟩

theorem strongOn_component {Q : I → I → Prop} (z : I) : StrongOn Q (component Q z) := by
  intro x y hx hy
  exact reach_inside_scc (hx.2.trans hy.1) hx hy

theorem strongOn_sccLevel [Fintype I] {Q : I → I → Prop} (hQ : Tournament Q) (l : ℕ) :
    StrongOn Q {y | sccLevel Q y = l} := by
  intro x y hx hy
  rw [← hx] at hy ⊢
  rw [sccLevel_fibre hQ] at hy ⊢
  exact strongOn_component x ((sameSCC_equivalence Q).refl x) hy

theorem reach_on_subtype {Q : I → I → Prop} {K : Set I} {x y : I}
    (h : Reach (Restrict Q K) x y) :
    ∀ hx hy, Reach (fun a b : K => Q a.1 b.1) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact fun _ _ => .refl
  | @tail a b _ hab ih =>
    intro hx hy
    exact (ih hx hab.1).tail hab.2.2

theorem tournament_on_subtype {Q : I → I → Prop} (hQ : Tournament Q) (K : Set I) :
    Tournament (fun a b : K => Q a.1 b.1) :=
  ⟨⟨fun a => hQ.1.1 a.1, fun a b => hQ.1.2 a.1 b.1⟩,
    fun a b h => hQ.2 a.1 b.1 (fun e => h (Subtype.ext e))⟩

theorem strong_sccLevel_subtype [Fintype I] {Q : I → I → Prop}
    (hQ : Tournament Q) (l : ℕ) :
    Strong (fun a b : {y | sccLevel Q y = l} => Q a.1 b.1) :=
  fun a b => reach_on_subtype (strongOn_sccLevel hQ l a.2 b.2) a.2 b.2

noncomputable def sccIndices [Fintype I] (Q : I → I → Prop) (l : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun x => sccLevel Q x = l)

theorem mem_sccIndices [Fintype I] {Q : I → I → Prop} {l : ℕ} {x : I} :
    x ∈ sccIndices Q l ↔ sccLevel Q x = l := by
  classical
  simp [sccIndices]

def sccCyclic [Fintype I] (Q : I → I → Prop) (l : ℕ) : Prop :=
  2 ≤ (sccIndices Q l).card

theorem sccLevel_noncyclic_small [Fintype I] {Q : I → I → Prop} {l : ℕ}
    (h : ¬ sccCyclic Q l) : (sccIndices Q l).card ≤ 1 := by
  unfold sccCyclic at h
  omega

theorem sccCyclic_realized [Fintype I] {Q : I → I → Prop} {l : ℕ}
    (h : sccCyclic Q l) : ∃ x, sccLevel Q x = l := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two h)
  exact ⟨x, mem_sccIndices.mp hx⟩

theorem sccLevel_eq_of_not_cyclic [Fintype I] {Q : I → I → Prop} {x y : I}
    (he : sccLevel Q x = sccLevel Q y) (hn : ¬ sccCyclic Q (sccLevel Q x)) : x = y := by
  classical
  by_contra ne
  have sub : ({x,y} : Finset I) ⊆ sccIndices Q (sccLevel Q x) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact mem_sccIndices.mpr rfl
    · have e := Finset.mem_singleton.mp hu
      subst u
      exact mem_sccIndices.mpr he.symm
  have cnt := Finset.card_le_card sub
  simp [ne] at cnt
  exact hn cnt

theorem exists_cyclic_scc_of_not_transitive [Fintype I] {Q : I → I → Prop}
    (hQ : Tournament Q) (hn : ¬ IsTrans I Q) : ∃ l, sccCyclic Q l := by
  classical
  by_contra no
  push Not at no
  apply hn
  constructor
  intro x y z hxy hyz
  by_contra hxz
  have nz : x ≠ z := fun e => hQ.1.2 x y hxy (e.symm ▸ hyz)
  have hz : Q z x := (hQ.2 x z nz).resolve_left hxz
  have he : sccLevel Q x = sccLevel Q y :=
    (sccLevel_eq_iff hQ).mpr ⟨.single hxy, (Relation.ReflTransGen.single hyz).tail hz⟩
  have eq := sccLevel_eq_of_not_cyclic he (no _)
  exact hQ.1.1 x (eq.symm ▸ hxy)

end TournamentZones

namespace TournamentZones

open OrientedBlowup

variable {I : Type*} [Fintype I]

noncomputable def precedingCyclic (Q : I → I → Prop) (l : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun x => sccCyclic Q (sccLevel Q x) ∧ sccLevel Q x < l)

theorem mem_precedingCyclic {Q : I → I → Prop} {l : ℕ} {x : I} :
    x ∈ precedingCyclic Q l ↔ sccCyclic Q (sccLevel Q x) ∧ sccLevel Q x < l := by
  classical
  simp [precedingCyclic]

theorem precedingCyclic_mono {Q : I → I → Prop} {l m : ℕ} (h : l ≤ m) :
    precedingCyclic Q l ⊆ precedingCyclic Q m := by
  intro x hx
  obtain ⟨hc, hl⟩ := mem_precedingCyclic.mp hx
  exact mem_precedingCyclic.mpr ⟨hc, hl.trans_le h⟩

theorem precedingCyclic_card_lt {Q : I → I → Prop} {l m : ℕ} (h : l < m)
    (hc : sccCyclic Q l) : (precedingCyclic Q l).card < (precedingCyclic Q m).card := by
  obtain ⟨x, hx⟩ := sccCyclic_realized hc
  apply Finset.card_lt_card (lt_of_le_not_ge (precedingCyclic_mono h.le) ?_)
  intro sub
  have hm : x ∈ precedingCyclic Q m := mem_precedingCyclic.mpr ⟨hx.symm ▸ hc, hx.symm ▸ h⟩
  exact (Nat.lt_irrefl _) (hx ▸ (mem_precedingCyclic.mp (sub hm)).2)

/-- Even levels are runs of consecutive singleton SCCs; odd levels are each
one non-singleton SCC. Counting preceding cyclic vertices avoids a choice
of representative for every SCC. -/
noncomputable def zoneLevel (Q : I → I → Prop) (l : ℕ) : ℕ := by
  classical
  exact 2 * (precedingCyclic Q l).card + if sccCyclic Q l then 1 else 0

def zoneCyclic (l : ℕ) : Prop := l % 2 = 1

theorem zoneCyclic_iff {Q : I → I → Prop} {l : ℕ} :
    zoneCyclic (zoneLevel Q l) ↔ sccCyclic Q l := by
  classical
  unfold zoneCyclic zoneLevel
  split_ifs with h
  · simp [h]
  · simp [h]

theorem zoneLevel_lt_of_left_cyclic {Q : I → I → Prop} {l m : ℕ} (h : l < m)
    (hc : sccCyclic Q l) : zoneLevel Q l < zoneLevel Q m := by
  classical
  have hh := precedingCyclic_card_lt h hc
  unfold zoneLevel
  split_ifs <;> omega

theorem zoneLevel_lt_of_right_cyclic {Q : I → I → Prop} {l m : ℕ} (h : l < m)
    (hc : sccCyclic Q m) : zoneLevel Q l < zoneLevel Q m := by
  classical
  by_cases hl : sccCyclic Q l
  · exact zoneLevel_lt_of_left_cyclic h hl
  have hh := Finset.card_le_card (precedingCyclic_mono (Q := Q) h.le)
  unfold zoneLevel
  simp only [hl, hc, ite_false, ite_true]
  omega

theorem zoneLevel_mono {Q : I → I → Prop} {l m : ℕ} (h : l ≤ m) :
    zoneLevel Q l ≤ zoneLevel Q m := by
  classical
  rcases Nat.lt_or_eq_of_le h with hl | rfl
  · by_cases hc : sccCyclic Q l
    · exact (zoneLevel_lt_of_left_cyclic hl hc).le
    · have hcnt := Finset.card_le_card (precedingCyclic_mono (Q := Q) h)
      unfold zoneLevel
      split_ifs <;> omega
  · exact le_rfl

theorem zoneLevel_eq_iff_of_cyclic {Q : I → I → Prop} {l m : ℕ} (hc : sccCyclic Q l) :
    zoneLevel Q l = zoneLevel Q m ↔ l = m := by
  constructor
  · intro e
    rcases Nat.lt_trichotomy l m with h | h | h
    · exact ((ne_of_lt (zoneLevel_lt_of_left_cyclic h hc)) e).elim
    · exact h
    · exact ((ne_of_lt (zoneLevel_lt_of_right_cyclic h hc)) e.symm).elim
  · exact congrArg (zoneLevel Q)

theorem zoneLevel_eq_iff_of_acyclic {Q : I → I → Prop} {l m : ℕ}
    (hl : ¬ sccCyclic Q l) (hm : ¬ sccCyclic Q m) :
    zoneLevel Q l = zoneLevel Q m ↔ precedingCyclic Q l = precedingCyclic Q m := by
  classical
  constructor
  · intro e
    have hc : (precedingCyclic Q l).card = (precedingCyclic Q m).card := by
      unfold zoneLevel at e
      simp only [hl, hm, ite_false, Nat.add_zero] at e
      omega
    rcases le_total l m with h | h
    · exact Finset.eq_of_subset_of_card_le (precedingCyclic_mono h) hc.ge
    · exact (Finset.eq_of_subset_of_card_le (precedingCyclic_mono h) hc.le).symm
  · intro e
    unfold zoneLevel
    simp [e, hl, hm]

theorem zoneLevel_between_acyclic {Q : I → I → Prop} {l m : ℕ}
    (he : zoneLevel Q l < zoneLevel Q m)
    (hl : ¬ sccCyclic Q l) (hm : ¬ sccCyclic Q m) :
    ∃ x, sccCyclic Q (sccLevel Q x) ∧
      zoneLevel Q l < zoneLevel Q (sccLevel Q x) ∧
      zoneLevel Q (sccLevel Q x) < zoneLevel Q m := by
  classical
  have hcnt : (precedingCyclic Q l).card < (precedingCyclic Q m).card := by
    unfold zoneLevel at he
    simp only [hl, hm, ite_false, Nat.add_zero] at he
    omega
  have nex : ∃ x ∈ precedingCyclic Q m, x ∉ precedingCyclic Q l := by
    by_contra n
    push Not at n
    exact (not_le_of_gt hcnt) (Finset.card_le_card n)
  obtain ⟨x, hxm, hxl⟩ := nex
  obtain ⟨hc, hxm⟩ := mem_precedingCyclic.mp hxm
  have hlt : l < sccLevel Q x := by
    by_contra hn
    have hle := Nat.le_of_not_gt hn
    have hne : sccLevel Q x ≠ l := fun e => hl (e ▸ hc)
    exact hxl (mem_precedingCyclic.mpr ⟨hc, lt_of_le_of_ne hle hne⟩)
  exact ⟨x, hc, zoneLevel_lt_of_right_cyclic hlt hc, zoneLevel_lt_of_left_cyclic hxm hc⟩

theorem scc_component_ncard {Q : I → I → Prop} (hQ : Tournament Q) (x : I) :
    (component Q x).ncard = (sccIndices Q (sccLevel Q x)).card := by
  rw [← sccLevel_fibre hQ]
  have e : ({y | sccLevel Q y = sccLevel Q x} : Set I) =
      (sccIndices Q (sccLevel Q x) : Set I) := by
    ext y
    exact mem_sccIndices.symm
  rw [e, Set.ncard_coe_finset]

theorem sccCyclic_iff_ncard {Q : I → I → Prop} (hQ : Tournament Q) (x : I) :
    sccCyclic Q (sccLevel Q x) ↔ 1 < (component Q x).ncard := by
  rw [scc_component_ncard hQ]
  rfl

theorem precedingCyclic_eq_profile {Q : I → I → Prop} (hQ : Tournament Q) {x : I}
    (hx : ¬ sccCyclic Q (sccLevel Q x)) :
    (precedingCyclic Q (sccLevel Q x) : Set I) = cyclicProfile Q 1 x := by
  rw [cyclicProfile_eq_order (A := Q) (zone := sccLevel Q) (cyclic := sccCyclic Q) (s := 1)
    (by intro a b h; exact sccLevel_mono (.single h)) (by intro a b h; exact sccLevel_forward hQ h)
    (fun y => (sccCyclic_iff_ncard hQ y).symm) hx]
  ext y
  exact mem_precedingCyclic

theorem zoneLevel_eq_same_acyclic_run {Q : I → I → Prop} (hQ : Tournament Q) {x y : I}
    (hx : ¬ sccCyclic Q (sccLevel Q x)) (hy : ¬ sccCyclic Q (sccLevel Q y)) :
    zoneLevel Q (sccLevel Q x) = zoneLevel Q (sccLevel Q y) ↔
      SameAcyclicRun (sccLevel Q) (sccCyclic Q) x y := by
  rw [same_acyclic_run_iff_profile (A := Q) (zone := sccLevel Q) (cyclic := sccCyclic Q) (s := 1)
    (by intro a b h; exact sccLevel_mono (.single h))
    (by intro a b h; exact sccLevel_forward hQ h) (fun v => (sccCyclic_iff_ncard hQ v).symm)
    (fun _ hc => sccCyclic_realized hc) hx hy, ← precedingCyclic_eq_profile hQ hx,
    ← precedingCyclic_eq_profile hQ hy]
  exact (zoneLevel_eq_iff_of_acyclic hx hy).trans Finset.coe_inj.symm

theorem sccIndices_eq_indicesInZone (Q : I → I → Prop) (l : ℕ) :
    sccIndices Q l = indicesInZone (sccLevel Q) l := by
  classical
  ext x
  simp [sccIndices, indicesInZone]

/-- Every cyclic SCC has a prime strongly connected quotient of order ≥3. -/
theorem prime_sccLevel_quotient {Q : I → I → Prop} (hQ : Tournament Q) {l : ℕ}
    (h : sccCyclic Q l) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ P : Fin n → Fin n → Prop,
      Tournament P ∧ Strong P ∧ IsPrime P ∧
      Nonempty (Partition (fun a b : {x | sccLevel Q x = l} => Q a.1 b.1) P) := by
  classical
  let K := {x | sccLevel Q x = l}
  let R : K → K → Prop := fun a b => Q a.1 b.1
  let : Fintype K := Fintype.ofFinite K
  have t : Tournament R := tournament_on_subtype hQ K
  have st : Strong R := strong_sccLevel_subtype hQ l
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  have xK : x ∈ K := mem_sccIndices.mp hx
  have yK : y ∈ K := mem_sccIndices.mp hy
  have ne : (⟨x, xK⟩ : K) ≠ ⟨y, yK⟩ := fun e => hxy (congrArg Subtype.val e)
  exact t.exists_prime_strong_partition st (t.strong_card_ge_three st ne)

end TournamentZones

