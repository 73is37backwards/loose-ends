module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.RelClasses
public import problems.oriented_tournament_blowup_saturation.lean.transitive_final

/-! Any finite transitive tournament may be reindexed by its strict
order, so the exact formula applies to the actual base relation. -/

@[expose] public section

namespace OrientedBlowup

variable {V I J : Type*} [Fintype V] [DecidableEq V]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A : V → V → Prop} {Q : I → I → Prop} {R : J → J → Prop} {s : ℕ}

def Copy.reindexTarget (C : Copy A Q s) (e : I ≃ J)
    (he : ∀ i j, Q i j ↔ R (e i) (e j)) : Copy A R s where
  part j := C.part (e.symm j)
  size j := C.size (e.symm j)
  disjoint i j ne := C.disjoint _ _ (fun h => ne (e.symm.injective h))
  cross i j ne x hx y hy := (C.cross _ _ (fun h => ne (e.symm.injective h)) x hx y hy).trans
    (by simpa using he (e.symm i) (e.symm j))

omit [Fintype V] [DecidableEq I] [DecidableEq J] in
theorem Copy.reindexTarget_carrier (C : Copy A Q s) (e : I ≃ J)
    (he : ∀ i j, Q i j ↔ R (e i) (e j)) : (C.reindexTarget e he).carrier = C.carrier := by
  ext x
  rw [Copy.mem_carrier,Copy.mem_carrier]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e.symm i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨e i,by simpa [Copy.reindexTarget] using hi⟩

omit [Fintype V] [DecidableEq I] [DecidableEq J] in
theorem plus_reindex_target (e : I ≃ J)
    (he : ∀ i j, Q i j ↔ R (e i) (e j)) : PlusCopy A Q s ↔ PlusCopy A R s := by
  constructor
  · rintro ⟨C,x,y,h,hnx,hny⟩
    exact ⟨C.reindexTarget e he,x,y,h,
      by rwa [Copy.reindexTarget_carrier],by rwa [Copy.reindexTarget_carrier]⟩
  · rintro ⟨C,x,y,h,hnx,hny⟩
    have hr (i j : J) : R i j ↔ Q (e.symm i) (e.symm j) := by
      simpa using (he (e.symm i) (e.symm j)).symm
    exact ⟨C.reindexTarget e.symm hr,x,y,h,
      by rwa [Copy.reindexTarget_carrier],by rwa [Copy.reindexTarget_carrier]⟩

omit [Fintype V] [DecidableEq I] [DecidableEq J] in
theorem literal_reindex_target (e : I ≃ J)
    (he : ∀ i j, Q i j ↔ R (e i) (e j)) : LiteralSat A Q s ↔ LiteralSat A R s := by
  unfold LiteralSat
  simp_rw [plus_reindex_target e he]

omit [DecidableEq I] in
theorem transitive_base_reindex (hQ : Tournament Q) (ht : IsTrans I Q) :
    ∃ e : I ≃ Fin (Fintype.card I), ∀ i j, Q i j ↔ TransArc (Fintype.card I) (e i) (e j) := by
  classical
  let : IsStrictTotalOrder I Q := {
    irrefl := hQ.1.1
    trans := ht.trans
    trichotomous := by
      intro i j h₁ h₂
      by_contra ne
      exact (hQ.2 i j ne).elim h₁ h₂ }
  let : LinearOrder I := linearOrderOfSTO Q
  let e := (Fintype.orderIsoFinOfCardEq I (rfl : Fintype.card I = Fintype.card I)).symm
  exact ⟨e.toEquiv, fun i j => e.lt_iff_lt.symm⟩

omit [DecidableEq I] in
theorem classified_transitive_literal_saturation (hQ : Tournament Q) (ht : IsTrans I Q)
    (hq : 2 ≤ Fintype.card I) (hs : 2 ≤ s)
    (n : ℕ) (hn : Fintype.card I*s+1 ≤ n)
    (large : 2*(Fintype.card I*s+1).choose 2+2 ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ LiteralSat B Q s ∧
      (arcs B).card = (Fintype.card I*s+1).choose 2 ∧
      ∀ D : Fin n → Fin n → Prop, Oriented D → LiteralSat D Q s →
        (Fintype.card I*s+1).choose 2 ≤ (arcs D).card := by
  obtain ⟨e,he⟩ := transitive_base_reindex hQ ht
  obtain ⟨B,hB,hBS,hcount,hmin⟩ := transitive_exact_at_order hq hs n hn large
  exact ⟨B,hB,(literal_reindex_target e he).mpr hBS,hcount,
    fun D hD hDS => hmin D hD ((literal_reindex_target e he).mp hDS)⟩

end OrientedBlowup
