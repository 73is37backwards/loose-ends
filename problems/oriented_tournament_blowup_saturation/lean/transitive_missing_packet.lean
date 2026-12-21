module

public import problems.oriented_tournament_blowup_saturation.lean.transitive_literal

@[expose] public section

namespace OrientedBlowup

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {A : V → V → Prop} {q s : ℕ}

abbrev MissingReach (A : V → V → Prop) : V → V → Prop :=
  Relation.ReflTransGen (fun x y => ¬ Adj A x y)

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem missingReach_symm {x y : V} (h : MissingReach A x y) : MissingReach A y x := by
  induction h with
  | refl => exact .refl
  | @tail z v p hv ih =>
    exact Relation.ReflTransGen.head (r := fun x y => ¬ Adj A x y)
      (fun hh => hv hh.symm) ih

noncomputable def missingBall (A : V → V → Prop) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (MissingReach A x)

omit [DecidableEq V] in
theorem missingBall_mem {x y : V} : y ∈ missingBall A x ↔ MissingReach A x y := by
  classical
  simp [missingBall]

/- Fill the transitive component packet from the actual missing-adjacency
    components; the only nontrivial external graph input is their size. -/
omit [Fintype J] in
theorem transitive_component_packet_of_missing {f : V → J}
    (h : CoreRules A (TransArc q) s) (hv : Nonempty V) (hf : Function.Surjective f)
    (he : ∀ x y, f x = f y ↔ MissingReach A x y)
    (hsmall : ∀ x, (missingBall A x).card ≤ s) :
    TransitiveComponentRules A f q s := by
  classical
  have hc : Complete (TransArc q) := (transArc_tournament q).2
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · intro x y ne
    by_contra hn
    exact ne ((he x y).mpr (.single hn))
  · intro i
    obtain ⟨x,hx⟩ := hf i
    have eq : componentSupport f {i} = missingBall A x := by
      ext y
      simp only [componentSupport_mem,Finset.mem_singleton,missingBall_mem,← he x y,hx]
      exact eq_comm
    rw [eq]
    exact hsmall x
  · intro C
    by_cases hz : ∃ x, x ∉ C.carrier
    · obtain ⟨x,hx⟩ := hz
      exact ⟨f x,fun y hy => (he y x).mpr (.single (h.outside C y hy x hx))⟩
    · obtain ⟨x⟩ := hv
      exact ⟨f x,fun y hy => (hz ⟨y,hy⟩).elim⟩
  · intro C i hint
    obtain ⟨x,hx⟩ := hf i
    obtain ⟨j,hj⟩ := C.mem_carrier.mp (hint x hx)
    refine ⟨j,?_⟩
    have path_in (y : V) (p : MissingReach A x y) : y ∈ C.part j := by
      induction p with
      | refl => exact hj
      | @tail z v p hv' ih =>
        have ex : f v = i := ((he x v).mpr (p.tail hv')).symm.trans hx
        obtain ⟨k,hk⟩ := C.mem_carrier.mp (hint v ex)
        by_cases eq : j = k
        · exact eq.symm ▸ hk
        · exact (hv' (C.adj_of_classes hc eq ih hk)).elim
    intro y hy
    exact path_in y ((he x y).mp (hx.trans hy.symm))

omit [Fintype V] [DecidableEq V] in
def missingSetoid (A : V → V → Prop) : Setoid V where
  r := MissingReach A
  iseqv := ⟨fun _ => .refl, fun p => missingReach_symm p, fun p r => p.trans r⟩

omit [Fintype J] [DecidableEq J] in
theorem exists_transitive_component_packet
    (h : CoreRules A (TransArc q) s) (hv : Nonempty V)
    (hsmall : ∀ x, (missingBall A x).card ≤ s) :
    ∃ k : ℕ, ∃ f : V → Fin k, TransitiveComponentRules A f q s := by
  classical
  let R := missingSetoid A
  let g : V → Quotient R := Quotient.mk R
  have onto : Function.Surjective g := Quotient.mk_surjective
  let _ : Finite (Quotient R) := Finite.of_surjective g onto
  let _ : Fintype (Quotient R) := Fintype.ofFinite _
  let e := Fintype.equivFin (Quotient R)
  let f : V → Fin (Fintype.card (Quotient R)) := e ∘ g
  have eq (x y : V) : f x = f y ↔ MissingReach A x y := by
    exact ⟨fun h => Quotient.exact (e.injective h),fun h => congrArg e (Quotient.sound h)⟩
  exact ⟨_,f,transitive_component_packet_of_missing h hv (e.surjective.comp onto) eq hsmall⟩


omit [Fintype J] [DecidableEq J] in
theorem transitive_exact_at_order_missing_ball (hq : 2 ≤ q) (hs : 2 ≤ s)
    (n : ℕ) (hn : q*s+1 ≤ n) (large : 2*(q*s+1).choose 2+2 ≤ n)
    (bound : ∀ B : Fin n → Fin n → Prop, Oriented B → LiteralSat B (TransArc q) s →
      ∀ a b, a ≠ b → Isolated B a → Isolated B b →
      ∀ x : Active B, (missingBall (activeArc B) x).card ≤ s) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ LiteralSat B (TransArc q) s ∧
      (arcs B).card = (q*s+1).choose 2 ∧
      ∀ D : Fin n → Fin n → Prop, Oriented D → LiteralSat D (TransArc q) s →
        (q*s+1).choose 2 ≤ (arcs D).card := by
  apply transitive_exact_at_order_components hq hs n hn large
  intro B hB hSat a b hab ha hb
  have hp : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  obtain ⟨⟨C⟩,hcore⟩ := sat_core_rules (transArc_tournament _).2 hs hp hSat hab ha hb
  have hcard := Finset.card_le_univ C.carrier
  rw [C.carrier_size,Fintype.card_fin] at hcard
  have hpos : 0 < q*s := Nat.mul_pos (by omega) (by omega)
  have he : Nonempty (Active B) := Fintype.card_pos_iff.mp (by omega)
  exact exists_transitive_component_packet hcore he (bound B hB hSat a b hab ha hb)

end OrientedBlowup


