module

public import problems.edge_ordered_diamond_d0.lean.upper
public import problems.edge_ordered_diamond_d0.lean.lower

/-! The exact ordered-diamond definition and finite factorial sandwich. -/

@[expose] public section


namespace EdgeOrderedDiamond

open scoped Sym2

variable {V : Type*}

def Copy.uses {G : Graph V} (C : Copy G) (e : Sym2 V) : Prop :=
  s(C.a,C.b) = e ∨ s(C.a,C.c) = e ∨ s(C.a,C.d) = e ∨
    s(C.b,C.d) = e ∨ s(C.b,C.c) = e

theorem uses_of_free [DecidableEq V] {G : Graph V} {e : Sym2 V} {z : ℚ}
    (hG : Free G) (C : Copy (insertEdge G e z)) : C.uses e := by
  by_contra h
  obtain ⟨h1,h⟩ := not_or.mp h
  obtain ⟨h2,h⟩ := not_or.mp h
  obtain ⟨h3,h⟩ := not_or.mp h
  obtain ⟨h4,h5⟩ := not_or.mp h
  exact hG.false { C with
      hAB := by simpa [insertEdge,h1] using C.hAB
      hAC := by simpa [insertEdge,h2] using C.hAC
      hAD := by simpa [insertEdge,h3] using C.hAD
      hBD := by simpa [insertEdge,h4] using C.hBD
      hBC := by simpa [insertEdge,h5] using C.hBC }

def MinSemisaturated [DecidableEq V] (G : Graph V) : Prop :=
  Valid G ∧ ∀ a b : V, a ≠ b → G s(a,b) = none →
    ∀ z : ℚ, (∀ e w, G e = some w → z < w) →
      ∃ C : Copy (insertEdge G s(a,b) z), C.uses s(a,b)

theorem minSemi_of_saturated [DecidableEq V] {G : Graph V} (h : Saturated G) :
    MinSemisaturated G := by
  refine ⟨h.1, ?_⟩
  intro a b hab hm z hz
  obtain ⟨C⟩ := h.2.2 a b hab hm z (fun e he => (lt_irrefl _ (hz e z he)))
  exact ⟨C, uses_of_free h.2.1 C⟩

def underlying {G : Graph V} (h : Valid G) : SimpleGraph V where
  Adj a b := G s(a,b) ≠ none
  symm := ⟨by intro a b h; rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨by intro a; simp [h.1]⟩

def totalLabel (G : Graph V) (a b : V) : ℚ := (G s(a,b)).getD 0

theorem underlying_edges [DecidableEq V] [Fintype V] {G : Graph V} (hv : Valid G)
    [DecidableRel (underlying hv).Adj] : (underlying hv).edgeFinset = edgeFinset G := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_edgeFinset]
    rfl

private theorem fresh_smallest [DecidableEq V] [Fintype V] (G : Graph V) :
    ∃ z : ℚ, ∀ e w, G e = some w → z < w := by
  let vals := insert 0 ((Finset.univ : Finset (Sym2 V)).image fun e => (G e).getD 0)
  have hn : vals.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  refine ⟨vals.min' hn-1,?_⟩
  intro e w h
  have hw : w ∈ vals := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨e,Finset.mem_univ _,by simp [h]⟩)
  linarith [Finset.min'_le vals w hw]

theorem reversal_of_minSemi [DecidableEq V] [Fintype V] {G : Graph V}
    (h : MinSemisaturated G) : Reversal (underlying h.1) (totalLabel G) := by
  intro a b hab hnon
  have hnon' : G s(a,b) = none := by simpa [underlying] using hnon
  obtain ⟨z,hz⟩ := fresh_smallest G
  obtain ⟨C,hu⟩ := h.2 a b hab hnon' z hz
  have he : s(C.a,C.b) = s(a,b) := by
    by_contra hn
    have hr := hz _ _ (by simpa [insertEdge,hn] using C.hAB)
    rcases hu with hu | hu | hu | hu | hu
    · exact hn hu
    · have hq : z = C.s' := by simpa [insertEdge,hu] using C.hAC
      linarith [C.rs]
    · have hq : z = C.t := by simpa [insertEdge,hu] using C.hAD
      linarith [C.rs, C.st]
    · have hq : z = C.u := by simpa [insertEdge,hu] using C.hBD
      linarith [C.rs, C.st, C.tu]
    · have hq : z = C.v := by simpa [insertEdge,hu] using C.hBC
      linarith [C.rs, C.st, C.tu, C.uv]
  have h1 : s(C.a,C.c) ≠ s(a,b) := by
    intro h'
    exact C.bc (Sym2.congr_right.1 (h'.trans he.symm)).symm
  have h2 : s(C.a,C.d) ≠ s(a,b) := by
    intro h'
    exact C.bd (Sym2.congr_right.1 (h'.trans he.symm)).symm
  have h3 : s(C.b,C.d) ≠ s(a,b) := by
    intro h'
    have he' : s(C.b,C.d) = s(C.b,C.a) := (h'.trans he.symm).trans Sym2.eq_swap
    exact C.ad (Sym2.congr_right.1 he').symm
  have h4 : s(C.b,C.c) ≠ s(a,b) := by
    intro h'
    have he' : s(C.b,C.c) = s(C.b,C.a) := (h'.trans he.symm).trans Sym2.eq_swap
    exact C.ac (Sym2.congr_right.1 he').symm
  have e1 : G s(C.a,C.c) = some C.s' := by simpa [insertEdge,h1] using C.hAC
  have e2 : G s(C.a,C.d) = some C.t := by simpa [insertEdge,h2] using C.hAD
  have e3 : G s(C.b,C.d) = some C.u := by simpa [insertEdge,h3] using C.hBD
  have e4 : G s(C.b,C.c) = some C.v := by simpa [insertEdge,h4] using C.hBC
  rcases Sym2.eq_iff.1 he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨C.c,C.d,by simp [underlying,←ha,e1],by simp [underlying,←hb,e4],
      by simp [underlying,←ha,e2],by simp [underlying,←hb,e3],
      by simpa [totalLabel,←ha,e1,e2] using C.st,
      by simpa [totalLabel,←hb,e3,e4] using C.uv⟩
  · exact ⟨C.d,C.c,by simp [underlying,←hb,e3],by simp [underlying,←ha,e2],
      by simp [underlying,←hb,e4],by simp [underlying,←ha,e1],
      by simpa [totalLabel,←hb,e3,e4] using C.uv,
      by simpa [totalLabel,←ha,e1,e2] using C.st⟩

theorem minSemi_lower [DecidableEq V] [Fintype V] {G : Graph V} (h : MinSemisaturated G)
    (k : ℕ) (hk : 16 ≤ k) (hn : (k-1).factorial < Fintype.card V) :
    Fintype.card V * (k-12) ≤ (edgeFinset G).card := by
  classical
  have hinj (x : V) : ((underlying h.1).neighborSet x).InjOn (totalLabel G x) := by
    intro y hy z hz h'
    have h1 : G s(x,y) ≠ none := hy
    have h2 : G s(x,z) ≠ none := hz
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨s', hs⟩ := Option.ne_none_iff_exists'.1 h2
    have e : r = s' := by simpa [totalLabel,hr,hs] using h'
    subst s'
    exact Sym2.congr_right.1 (h.1.2 hr hs)
  rw [← underlying_edges h.1]
  exact reversed_neighbor_lower (underlying h.1) (totalLabel G) hinj
    (reversal_of_minSemi h) k hk hn

/-- Finite bounds bracketing saturation and semisaturation for minimum and every insertion position.
The upper construction works for every insertion position; the lower needs only the minimum. -/
theorem factorial_bounds (k t : ℕ) (hk : 16 ≤ k)
    (hl : (k-1).factorial < k+2+t) (hu : t ≤ k.factorial) :
    (∀ G : Graph (Vertex k t), MinSemisaturated G → (k+2+t)*(k-12) ≤ (edgeFinset G).card) ∧
    (∃ G : Graph (Vertex k t), Saturated G ∧ (edgeFinset G).card ≤ (k+2)*(k+2+t)) := by
  refine ⟨?_, all_positions_upper k t hu⟩
  intro G hG
  have hw : Fintype.card (Vertex k t) = k+2+t := by simp [Vertex, Hub, Nat.add_comm, Nat.add_left_comm]
  rw [← hw] at hl ⊢
  exact minSemi_lower hG k hk hl

end EdgeOrderedDiamond

