module

public import problems.edge_ordered_diamond_family.lean.ordered_graph
public import problems.edge_ordered_diamond_family.lean.min_degree_lower

@[expose] public section

namespace OrderedDiamondFamily
open scoped Sym2
open EdgeOrderedDiamond (Graph Valid insertEdge edgeFinset underlying totalLabel)
open Finset

/-- The nonreversed central-minimum orders of Figure 1. -/
def FigurePattern.nonreversed (p : FigurePattern) : Prop :=
  p = .d3 ∨ p = .d4 ∨ p = .d5

variable {V : Type*} [DecidableEq V] [Fintype V] {p : FigurePattern} {G : Graph V}

omit [DecidableEq V] [Fintype V] in
/-- One fixed wing order cannot hold on both orientations of a labeled K₂,₂. -/
private theorem not_transpose {L : V → V → ℚ} (hs : ∀ x y, L x y = L y x)
    {a b v w x y i j : V} (hp : p.nonreversed)
    (h : Wings p (L a v) (L a w) (L b w) (L b v))
    (h' : Wings p (L x i) (L x j) (L y j) (L y i))
    (hxy : (x = v ∧ y = w) ∨ (x = w ∧ y = v))
    (hij : (i = a ∧ j = b) ∨ (i = b ∧ j = a)) : False := by
  rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
    rcases hij with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;>
    simp only [hx,hy,hi,hj,hs v a,hs v b,hs w a,hs w b] at h' <;>
    rcases hp with rfl | rfl | rfl <;>
    simp only [Wings] at h h' <;>
    obtain ⟨_,_,_⟩ := h <;> obtain ⟨_,_,_⟩ := h' <;> linarith

private theorem labeled_two_hubs_impossible (hp : p.nonreversed) (h : MinSemi p G)
    {a b : V} (hab : a ≠ b)
    (hs : ∀ u v : V,
       (underlying h.1).Adj u v ↔ ((u = a ∨ u = b) ∧ (v ≠ a ∧ v ≠ b)) ∨
                   ((v = a ∨ v = b) ∧ (u ≠ a ∧ u ≠ b))) : False := by
  obtain ⟨z,hz⟩ := fresh_smallest G
  have hn : G s(a,b) = none := by
    by_contra he
    have hh := (hs a b).1 he
    tauto
  obtain ⟨C,hC⟩ := h.2 a b hab hn z hz
  have hCctr := center_of_smallest hz C hC
  have hs' (u v : V) :
      (underlying h.1).Adj u v ↔ ((u = C.a ∨ u = C.b) ∧ (v ≠ C.a ∧ v ≠ C.b)) ∨
                   ((v = C.a ∨ v = C.b) ∧ (u ≠ C.a ∧ u ≠ C.b)) := by
    rcases Sym2.eq_iff.1 hCctr with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa only [ha,hb] using hs u v
    · rw [ha,hb,hs]
      tauto
  have hv : C.v ≠ C.a ∧ C.v ≠ C.b := ⟨C.av.symm,C.bv.symm⟩
  have hw : C.w ≠ C.a ∧ C.w ≠ C.b := ⟨C.aw.symm,C.bw.symm⟩
  have hN : G s(C.v,C.w) = none := by
    by_contra he
    have hh := (hs' C.v C.w).1 he
    tauto
  obtain ⟨D,hD⟩ := h.2 C.v C.w C.vw hN z hz
  have hDctr := center_of_smallest hz D hD
  have hx : (D.a = C.v ∧ D.b = C.w) ∨ (D.a = C.w ∧ D.b = C.v) :=
    Sym2.eq_iff.1 hDctr
  obtain ⟨Cav,Caw,Cbw,Cbv⟩ := C.old_wings hCctr
  obtain ⟨Dav,Daw,Dbw,Dbv⟩ := D.old_wings hDctr
  have hnD : D.a ≠ C.a ∧ D.a ≠ C.b := by
    rcases hx with ⟨ha,_⟩ | ⟨ha,_⟩
    · simpa [ha] using hv
    · simpa [ha] using hw
  have hDva : D.v = C.a ∨ D.v = C.b := by
    have hV : (underlying h.1).Adj D.a D.v := by simp [underlying,Dav]
    have hV' := (hs' D.a D.v).1 hV
    tauto
  have hDwa : D.w = C.a ∨ D.w = C.b := by
    have hW : (underlying h.1).Adj D.a D.w := by simp [underlying,Daw]
    have hW' := (hs' D.a D.w).1 hW
    tauto
  have hDvw : (D.v = C.a ∧ D.w = C.b) ∨ (D.v = C.b ∧ D.w = C.a) := by
    rcases hDva with h1 | h1 <;> rcases hDwa with h2 | h2
    · exact (D.vw (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h1,h2⟩
    · exact (D.vw (h1.trans h2.symm)).elim
  have hCW : Wings p (totalLabel G C.a C.v) (totalLabel G C.a C.w)
      (totalLabel G C.b C.w) (totalLabel G C.b C.v) := by
    simpa [totalLabel,Cav,Caw,Cbw,Cbv] using C.wingOrder
  have hDW : Wings p (totalLabel G D.a D.v) (totalLabel G D.a D.w)
      (totalLabel G D.b D.w) (totalLabel G D.b D.v) := by
    simpa [totalLabel,Dav,Daw,Dbw,Dbv] using D.wingOrder
  exact not_transpose (fun x y => by simp [totalLabel,Sym2.eq_swap]) hp hCW hDW hx hDvw

private theorem min_one_edge_at_two {p : FigurePattern} (h : MinSemi p G)
    (hn : Fintype.card V = 2) : 1 ≤ (edgeFinset G).card := by
  let e := Fintype.equivFin V
  let a := e.symm ⟨0, by omega⟩
  let b := e.symm ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro he
    have hh := congrArg (fun v => (e v).val) he
    simp [a,b] at hh
  have hp : G s(a,b) ≠ none := by
    intro hnAB
    obtain ⟨z,hz⟩ := fresh_smallest G
    obtain ⟨C, hC⟩ := h.2 a b hab hnAB z hz
    let f : Fin 4 → V := ![C.a,C.b,C.v,C.w]
    have hf : Function.Injective f := by
      intro i j hh
      fin_cases i <;> fin_cases j <;> simp [f] at hh ⊢
      all_goals first | exact (C.ab hh).elim | exact (C.av hh).elim | exact (C.aw hh).elim |
        exact (C.bv hh).elim | exact (C.bw hh).elim | exact (C.vw hh).elim |
        exact (C.ab hh.symm).elim | exact (C.av hh.symm).elim | exact (C.aw hh.symm).elim |
        exact (C.bv hh.symm).elim | exact (C.bw hh.symm).elim | exact (C.vw hh.symm).elim
    have hh := Fintype.card_le_of_injective f hf
    simp [hn] at hh
  exact one_le_card.2 ⟨s(a,b), EdgeOrderedDiamond.mem_edgeFinset.2 hp⟩

/-- A sharp edge lower bound already under minimum semisaturation. -/
theorem linear_min_lower (hp : p.nonreversed) (h : MinSemi p G)
    (hn : 2 ≤ Fintype.card V) : 2 * Fintype.card V - 3 ≤ (edgeFinset G).card := by
  classical
  by_cases hn' : Fintype.card V = 2
  · simpa [hn'] using min_one_edge_at_two h hn'
  by_contra! hsmall
  have hs : CommonTwo (underlying h.1) := min_two_common h
  have hm : (underlying h.1).edgeFinset.card < 2 * Fintype.card V - 3 := by
    rwa [EdgeOrderedDiamond.underlying_edges h.1]
  obtain ⟨a,b,hab,hJ⟩ := CommonTwo.two_hubs_of_sparse (underlying h.1) hs (by omega) hm
  exact labeled_two_hubs_impossible hp h hab hJ

end OrderedDiamondFamily


