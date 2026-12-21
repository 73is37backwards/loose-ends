module

public import problems.oriented_tournament_blowup_saturation.lean.transitive_missing_packet
public import problems.oriented_tournament_blowup_saturation.lean.missing_graph_bridge

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {q s t : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem missingReach_iff_graph_reachable (x y : V) :
    MissingReach A x y ↔ (missingGraph A).Reachable x y := by
  rw [SimpleGraph.reachable_eq_reflTransGen]
  constructor
  · intro p
    induction p with
    | refl => exact .refl
    | @tail z v p hv ih =>
      classical
      by_cases eq : z = v
      · exact eq ▸ ih
      · exact ih.tail ⟨eq,hv⟩
  · intro p
    exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ p

omit [DecidableEq V] in
theorem missingBall_card_eq_supp (x : V) :
    (missingBall A x).card = ((missingGraph A).connectedComponentMk x).supp.ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  have eq : (missingBall A x : Set V) = ((missingGraph A).connectedComponentMk x).supp := by
    ext y
    rw [Finset.mem_coe,missingBall_mem,SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq,missingReach_iff_graph_reachable]
    exact SimpleGraph.reachable_comm
  rw [eq]

theorem transitive_missing_ball_bound (hA : Oriented A)
    (h : CoreRules A (TransArc q) s) (hq : 2 ≤ q) (hs : 2 ≤ s)
    (ht : 0 < t) (hsize : Fintype.card V = q*s+t) (x : V) :
    (missingBall A x).card ≤ s := by
  rw [missingBall_card_eq_supp]
  have hc : Complete (TransArc q) := (transArc_tournament _).2
  have hq' : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  have hz : Fintype.card V = Fintype.card (Fin q)*s+t := by simpa using hsize
  exact missing_support_small h hc hA.1 hq' (by omega) (by omega) hz _

/-- Literal exact order once positivity of the residue has been wired into
    the active-core interface. -/
theorem transitive_exact_at_order_positive_core (hq : 2 ≤ q) (hs : 2 ≤ s)
    (n : ℕ) (hn : q*s+1 ≤ n) (large : 2*(q*s+1).choose 2+2 ≤ n)
    (positive : ∀ B : Fin n → Fin n → Prop, Oriented B → LiteralSat B (TransArc q) s →
      ∀ a b, a ≠ b → Isolated B a → Isolated B b →
      q*s < Fintype.card (Active B)) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ LiteralSat B (TransArc q) s ∧
      (arcs B).card = (q*s+1).choose 2 ∧
      ∀ D : Fin n → Fin n → Prop, Oriented D → LiteralSat D (TransArc q) s →
        (q*s+1).choose 2 ≤ (arcs D).card := by
  apply transitive_exact_at_order_missing_ball hq hs n hn large
  intro B hB hSat a b hab ha hb x
  have hq' : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  obtain ⟨_,hcore⟩ := sat_core_rules (transArc_tournament q).2 hs hq' hSat hab ha hb
  have hpos := positive B hB hSat a b hab ha hb
  let t := Fintype.card (Active B)-q*s
  have ht : 0 < t := by dsimp [t]; omega
  have hsize : Fintype.card (Active B) = q*s+t := by dsimp [t]; omega
  have hh : Oriented (activeArc B) :=
    ⟨fun z => hB.1 z.1,fun u v h => hB.2 u.1 v.1 h⟩
  exact transitive_missing_ball_bound hh hcore hq hs ht hsize x


/-- For q≥2, s≥2 the eventual exact oriented saturation constant for a
    balanced blow-up of a transitive tournament together with an isolated
    directed arc is binom(qs+1, 2). -/
theorem transitive_exact_at_order (hq : 2 ≤ q) (hs : 2 ≤ s)
    (n : ℕ) (hn : q*s+1 ≤ n) (large : 2*(q*s+1).choose 2+2 ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ LiteralSat B (TransArc q) s ∧
      (arcs B).card = (q*s+1).choose 2 ∧
      ∀ D : Fin n → Fin n → Prop, Oriented D → LiteralSat D (TransArc q) s →
        (q*s+1).choose 2 ≤ (arcs D).card := by
  apply transitive_exact_at_order_positive_core hq hs n hn large
  intro B hB hSat a b hab ha hb
  have hq' : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  obtain ⟨⟨C⟩,hcore⟩ := sat_core_rules (transArc_tournament q).2 hs hq' hSat hab ha hb
  have ht := active_core_positive_residue C hcore hq' (by omega)
  rw [Finset.card_compl,C.carrier_size,Fintype.card_fin] at ht
  omega

end OrientedBlowup


