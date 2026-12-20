module

public import problems.edge_ordered_diamond_d0.lean.bridge
public import problems.edge_ordered_diamond_d0.lean.asymptotic

/-! Common definitions for the six central-minimum patterns in Figure 1. -/

@[expose] public section

set_option autoImplicit false

namespace OrderedDiamondFamily

open scoped Sym2
open EdgeOrderedDiamond (Graph Valid Extends insertEdge edgeFinset underlying totalLabel Reversal)

inductive FigurePattern where
  | d0 | d1 | d2 | d3 | d4 | d5
  deriving DecidableEq

/-- Order of the four noncentral edges, using the authors' vertex names. -/
def Wings (p : FigurePattern) (av aw bw bv : ℚ) : Prop :=
  match p with
  | .d0 => av < aw ∧ aw < bw ∧ bw < bv
  | .d1 => av < bw ∧ bw < aw ∧ aw < bv
  | .d2 => av < bw ∧ bw < bv ∧ bv < aw
  | .d3 => av < aw ∧ aw < bv ∧ bv < bw
  | .d4 => av < bv ∧ bv < aw ∧ aw < bw
  | .d5 => av < bv ∧ bv < bw ∧ bw < aw

def FigurePattern.reversed (p : FigurePattern) : Prop :=
  p = .d0 ∨ p = .d1 ∨ p = .d2

structure Copy {V : Type*} (p : FigurePattern) (G : Graph V) where
  a : V
  b : V
  v : V
  w : V
  ab : a ≠ b
  av : a ≠ v
  aw : a ≠ w
  bv : b ≠ v
  bw : b ≠ w
  vw : v ≠ w
  labAB : ℚ
  labAV : ℚ
  labAW : ℚ
  labBW : ℚ
  labBV : ℚ
  hAB : G s(a,b) = some labAB
  hAV : G s(a,v) = some labAV
  hAW : G s(a,w) = some labAW
  hBW : G s(b,w) = some labBW
  hBV : G s(b,v) = some labBV
  smallest : labAB < labAV
  wingOrder : Wings p labAV labAW labBW labBV

variable {V : Type*} {p : FigurePattern} {G H : Graph V}

theorem Copy.center_lt_aw (C : Copy p G) : C.labAB < C.labAW := by
  have hh := C.wingOrder
  have hmin := C.smallest
  cases p <;> simp only [Wings] at hh <;> obtain ⟨_,_,_⟩ := hh <;> linarith

theorem Copy.center_lt_bw (C : Copy p G) : C.labAB < C.labBW := by
  have hh := C.wingOrder
  have hmin := C.smallest
  cases p <;> simp only [Wings] at hh <;> obtain ⟨_,_,_⟩ := hh <;> linarith

theorem Copy.center_lt_bv (C : Copy p G) : C.labAB < C.labBV := by
  have hh := C.wingOrder
  have hmin := C.smallest
  cases p <;> simp only [Wings] at hh <;> obtain ⟨_,_,_⟩ := hh <;> linarith

theorem Copy.reversed (C : Copy p G) (hp : p.reversed) :
    C.labAV < C.labAW ∧ C.labBW < C.labBV := by
  have ho := C.wingOrder
  rcases hp with rfl | rfl | rfl <;>
    simp only [Wings] at ho <;> obtain ⟨_,_,_⟩ := ho <;>
    constructor <;> linarith

def Free (p : FigurePattern) (G : Graph V) : Prop := IsEmpty (Copy p G)

def Copy.uses (C : Copy p G) (e : Sym2 V) : Prop :=
  s(C.a,C.b) = e ∨ s(C.a,C.v) = e ∨ s(C.a,C.w) = e ∨ s(C.b,C.w) = e ∨ s(C.b,C.v) = e

def Copy.mono (C : Copy p G) (h : Extends G H) : Copy p H :=
  { C with
    hAB := h C.hAB
    hAV := h C.hAV
    hAW := h C.hAW
    hBW := h C.hBW
    hBV := h C.hBV }

theorem Copy.mono_uses (C : Copy p G) (h : Extends G H) (e : Sym2 V) :
    (C.mono h).uses e ↔ C.uses e := Iff.rfl

theorem uses_of_free [DecidableEq V] {e : Sym2 V} {z : ℚ}
    (hG : Free p G) (C : Copy p (insertEdge G e z)) : C.uses e := by
  by_contra hn
  simp only [Copy.uses, not_or] at hn
  exact hG.false
    { C with hAB := by simpa [insertEdge, hn.1] using C.hAB
             hAV := by simpa [insertEdge, hn.2.1] using C.hAV
             hAW := by simpa [insertEdge, hn.2.2.1] using C.hAW
             hBW := by simpa [insertEdge, hn.2.2.2.1] using C.hBW
             hBV := by simpa [insertEdge, hn.2.2.2.2] using C.hBV }

def MinSemi [DecidableEq V] (p : FigurePattern) (G : Graph V) : Prop :=
  Valid G ∧ ∀ a b : V, a ≠ b → G s(a,b) = none →
    ∀ z : ℚ, (∀ e t, G e = some t → z < t) →
      ∃ C : Copy p (insertEdge G s(a,b) z), C.uses s(a,b)

def EverySemi [DecidableEq V] (p : FigurePattern) (G : Graph V) : Prop :=
  Valid G ∧ ∀ a b : V, a ≠ b → G s(a,b) = none →
    ∀ z : ℚ, (∀ e, G e ≠ some z) →
      ∃ C : Copy p (insertEdge G s(a,b) z), C.uses s(a,b)

theorem every_to_min [DecidableEq V] (h : EverySemi p G) : MinSemi p G := by
  refine ⟨h.1, ?_⟩
  intro a b hab he z hz
  exact h.2 a b hab he z fun e heq => (lt_irrefl _) (hz e z heq)

theorem fresh_smallest [DecidableEq V] [Fintype V] (G : Graph V) :
    ∃ z : ℚ, ∀ e t, G e = some t → z < t := by
  let vals := insert 0 ((Finset.univ : Finset (Sym2 V)).image fun e => (G e).getD 0)
  have hn : vals.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨vals.min' hn-1, ?_⟩
  intro e t h
  have hm : t ∈ vals := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨e, Finset.mem_univ _, by simp [h]⟩)
  linarith [Finset.min'_le vals t hm]

/-- At the smallest insertion position any new copy uses the insertion as its center. -/
theorem center_of_smallest [DecidableEq V] {e : Sym2 V} {z : ℚ}
    (hz : ∀ f t, G f = some t → z < t)
    (C : Copy p (insertEdge G e z)) (hC : C.uses e) : s(C.a,C.b) = e := by
  by_contra hn
  have ho := hz _ _ (by simpa [insertEdge, hn] using C.hAB)
  rcases hC with h | h | h | h | h
  · exact hn h
  · have hh : z = C.labAV := by simpa [insertEdge, h] using C.hAV
    linarith [C.smallest]
  · have hh : z = C.labAW := by simpa [insertEdge, h] using C.hAW
    linarith [C.center_lt_aw]
  · have hh : z = C.labBW := by simpa [insertEdge, h] using C.hBW
    linarith [C.center_lt_bw]
  · have hh : z = C.labBV := by simpa [insertEdge, h] using C.hBV
    linarith [C.center_lt_bv]

/-- A new central edge has the four old wings in the original host. -/
theorem Copy.old_wings [DecidableEq V] {e : Sym2 V} {z : ℚ}
    (C : Copy p (insertEdge G e z)) (he : s(C.a,C.b) = e) :
    G s(C.a,C.v) = some C.labAV ∧ G s(C.a,C.w) = some C.labAW ∧
    G s(C.b,C.w) = some C.labBW ∧ G s(C.b,C.v) = some C.labBV := by
  have h1 : s(C.a,C.v) ≠ e := by
    intro h
    exact C.bv (Sym2.congr_right.1 (h.trans he.symm)).symm
  have h2 : s(C.a,C.w) ≠ e := by
    intro h
    exact C.bw (Sym2.congr_right.1 (h.trans he.symm)).symm
  have h3 : s(C.b,C.w) ≠ e := by
    intro h
    exact C.aw (Sym2.congr_right.1 ((h.trans he.symm).trans Sym2.eq_swap)).symm
  have h4 : s(C.b,C.v) ≠ e := by
    intro h
    exact C.av (Sym2.congr_right.1 ((h.trans he.symm).trans Sym2.eq_swap)).symm
  exact ⟨by simpa [insertEdge,h1] using C.hAV, by simpa [insertEdge,h2] using C.hAW,
    by simpa [insertEdge,h3] using C.hBW, by simpa [insertEdge,h4] using C.hBV⟩

theorem reversal_of_min [DecidableEq V] [Fintype V] (hp : p.reversed)
    (h : MinSemi p G) : Reversal (underlying h.1) (totalLabel G) := by
  intro a b hab hnon
  have hnon' : G s(a,b) = none := by simpa [underlying] using hnon
  obtain ⟨z,hz⟩ := fresh_smallest G
  obtain ⟨C,hu⟩ := h.2 a b hab hnon' z hz
  have he := center_of_smallest hz C hu
  obtain ⟨ha,hb,hc,hd⟩ := C.old_wings he
  obtain ⟨haord,hbord⟩ := C.reversed hp
  rcases Sym2.eq_iff.1 he with ⟨hA,hB⟩ | ⟨hA,hB⟩
  · exact ⟨C.v,C.w,
      by simp [underlying,←hA,ha], by simp [underlying,←hB,hd],
      by simp [underlying,←hA,hb], by simp [underlying,←hB,hc],
      by simpa [totalLabel,←hA,ha,hb] using haord,
      by simpa [totalLabel,←hB,hc,hd] using hbord⟩
  · exact ⟨C.w,C.v,
      by simp [underlying,←hB,hc], by simp [underlying,←hA,hb],
      by simp [underlying,←hB,hd], by simp [underlying,←hA,ha],
      by simpa [totalLabel,←hB,hc,hd] using hbord,
      by simpa [totalLabel,←hA,ha,hb] using haord⟩

theorem family_lower [DecidableEq V] [Fintype V] (hp : p.reversed)
    (h : MinSemi p G) (k : ℕ) (hk : 16 ≤ k) (hn : (k-1).factorial < Fintype.card V) :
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
  rw [← EdgeOrderedDiamond.underlying_edges h.1]
  exact EdgeOrderedDiamond.reversed_neighbor_lower (underlying h.1) (totalLabel G) hinj
    (reversal_of_min hp h) k hk hn

/-- The order-independent common-neighbor consequence of minimum semisaturation. -/
def TwoCommon (J : SimpleGraph V) : Prop :=
  ∀ a b, a ≠ b → ¬J.Adj a b → ∃ v w, v ≠ w ∧
    J.Adj a v ∧ J.Adj b v ∧ J.Adj a w ∧ J.Adj b w

theorem min_two_common [DecidableEq V] [Fintype V] (h : MinSemi p G) :
    TwoCommon (underlying h.1) := by
  intro a b hab hnon
  have he : G s(a,b) = none := by simpa [underlying] using hnon
  obtain ⟨z,hz⟩ := fresh_smallest G
  obtain ⟨C,hu⟩ := h.2 a b hab he z hz
  have hc := center_of_smallest hz C hu
  obtain ⟨hv,hw,hw',hv'⟩ := C.old_wings hc
  rcases Sym2.eq_iff.1 hc with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨C.v,C.w,C.vw,by simp [underlying,←ha,hv],by simp [underlying,←hb,hv'],
           by simp [underlying,←ha,hw],by simp [underlying,←hb,hw']⟩
  · exact ⟨C.v,C.w,C.vw,by simp [underlying,←hb,hv'],by simp [underlying,←ha,hv],
           by simp [underlying,←hb,hw'],by simp [underlying,←ha,hw]⟩

end OrderedDiamondFamily

