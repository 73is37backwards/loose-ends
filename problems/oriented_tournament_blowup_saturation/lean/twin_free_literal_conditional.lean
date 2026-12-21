module

public import problems.oriented_tournament_blowup_saturation.lean.twin_free_construction

@[expose] public section

namespace OrientedBlowup

variable {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {B : W → W → Prop} {Q : I → I → Prop} {s : ℕ}

omit [DecidableEq I] in
theorem twin_free_core_of_size (h : CoreRules A Q s)
    (hA : Oriented A) (hQ : Tournament Q)
    (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (hsize : Fintype.card V = (Fintype.card I+1)*s) :
    HasTwinFreeCompletion Q ∧ (arcs A).card = constSize I s := by
  classical
  have hb : Blocks A s := core_blocks_universal h hQ.2 hA.1 hsize hq hs
  have hR := quotient_tournament hA hb
  have hc := quotient_card h hQ.2 hQ.1.1 hb hA.1 hsize hs hq
  have huniform (x y : V) := quotient_uniform h hQ.2 hb hA.1 hsize hs hq (x := x) (y := y)
  have size := class_card hb hA.1 (show 0<s by omega)
  rw [hsize] at size
  have hcount : Fintype.card (Classes A) = Fintype.card I+1 :=
    (Nat.eq_of_mul_eq_mul_right (show 0<s by omega) size).symm
  have hf := fiber_card_actual hb hA.1
  constructor
  · exact hasTwinFreeCompletion_of_uniform_core h hR hc hs (classOf A) huniform hf hcount
  · rw [quotient_count _ huniform hf,tournament_arcs hR,hcount,Nat.mul_comm]
    rfl

/-- The remaining structural hypothesis can be supplied separately for
    every active graph at the chosen ambient order. Q's nontransitivity
    is needed to prove this rule, not used in the literal reduction. -/
def SharpActiveSize (W : Type*) [Fintype W] [DecidableEq W] (Q : I → I → Prop) (s : ℕ) : Prop :=
  ∀ A : W → W → Prop, Copy (activeArc A) Q s →
    CoreRules (activeArc A) Q s → Oriented (activeArc A) →
    Fintype.card (Active A) = (Fintype.card I+1)*s

omit [DecidableEq I] in
theorem literal_sat_forward_twin_free_of_size (hsize : SharpActiveSize W Q s)
    (hB : Oriented B) (hT : Tournament Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (h : LiteralSat B Q s) {a b : W} (hab : a ≠ b) (ha : Isolated B a) (hb : Isolated B b) :
    HasTwinFreeCompletion Q ∧ (arcs B).card = constSize I s := by
  classical
  obtain ⟨⟨C⟩,hcore⟩ := sat_core_rules hT.2 hs (by omega) h hab ha hb
  have hor : Oriented (activeArc B) :=
    ⟨fun x => hB.1 x.1,fun x y => hB.2 x.1 y.1⟩
  have hc := twin_free_core_of_size hcore hor hT hs hq (hsize B C hcore hor)
  exact ⟨hc.1,(arc_count_active B).symm.trans hc.2⟩

omit [DecidableEq I] in
theorem eventual_lower_literal_twin_free_of_size (hsize : SharpActiveSize W Q s)
    (hB : Oriented B) (hT : Tournament Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (h : LiteralSat B Q s) (hn : 2*constSize I s+2 ≤ Fintype.card W)
    (he : (arcs B).card ≤ constSize I s) :
    HasTwinFreeCompletion Q ∧ (arcs B).card = constSize I s := by
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := B) (by omega)
  exact literal_sat_forward_twin_free_of_size hsize hB hT hs hq h hab ha hb

omit [DecidableEq I] in
theorem no_twin_free_completion_linear_lower_of_size (hsize : SharpActiveSize W Q s)
    (hB : Oriented B) (hT : Tournament Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (h : LiteralSat B Q s) (hn : ¬ HasTwinFreeCompletion Q) :
    Fintype.card W ≤ 2*(arcs B).card+1 := by
  by_contra fail
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := B) (by omega)
  exact hn (literal_sat_forward_twin_free_of_size hsize hB hT hs hq h hab ha hb).1

theorem twin_free_exact_at_order_of_size (hsize : SharpActiveSize W Q s)
    (hT : Tournament Q) (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (hc : HasTwinFreeCompletion Q)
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
    obtain ⟨B,hB,hBS,_,_,hcnt⟩ := literal_sat_converse_no_twins hT hs (by omega) hc ab
    have heq : Fintype.card ((Fin (Fintype.card I+1) × Fin s) ⊕ Fin t) = Fintype.card W := by
      simp [Fintype.card_sum,Fintype.card_prod,t]
      omega
    let e := Fintype.equivOfCardEq heq
    exact ⟨relabel e B,relabel_oriented e hB,relabel_sat e hBS,(relabel_count (A := B) e).trans hcnt⟩
  · intro B hB hsat
    by_contra e
    have hh := (eventual_lower_literal_twin_free_of_size hsize hB hT hs hq hsat hn (by omega)).2
    exact e hh.ge

/-- Exact eventual value or two-sided linear bounds, with the sole
    substantive conditional premise that the active core has the sharp size. -/
theorem classified_twin_free_literal_saturation_of_size
    (hsize : SharpActiveSize W Q s) (hT : Tournament Q)
    (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I)
    (hn : 2*constSize I s+2 ≤ Fintype.card W)
    (hn' : (Fintype.card I+1)*s+2 ≤ Fintype.card W) :
    (HasTwinFreeCompletion Q →
      (∃ B : W → W → Prop, Oriented B ∧ LiteralSat B Q s ∧ (arcs B).card = constSize I s) ∧
      (∀ B : W → W → Prop, Oriented B → LiteralSat B Q s → constSize I s ≤ (arcs B).card)) ∧
    (¬ HasTwinFreeCompletion Q →
      (∃ B : W → W → Prop, Oriented B ∧ LiteralSat B Q s ∧
          (arcs B).card ≤ 2*(Fintype.card I*s)*Fintype.card W) ∧
      (∀ B : W → W → Prop, Oriented B → LiteralSat B Q s →
          Fintype.card W ≤ 2*(arcs B).card+1)) := by
  constructor
  · intro hc
    exact twin_free_exact_at_order_of_size hsize hT hs hq hc hn hn'
  · intro hc
    refine ⟨linear_upper_at_order hT hs (by omega) ?_,?_⟩
    · rw [Nat.add_mul,one_mul] at hn'
      omega
    · intro B hB hsB
      exact no_twin_free_completion_linear_lower_of_size hsize hB hT hs hq hsB hc

end OrientedBlowup

