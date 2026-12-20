module

public import problems.edge_ordered_diamond_family.lean.ordered_graph

/-! Every-position saturation using two auxiliary hubs for each reversed pattern. -/

@[expose] public section

set_option autoImplicit false

namespace OrderedDiamondFamily

open scoped Sym2
open EdgeOrderedDiamond (Graph Valid Extends insertEdge edgeFinset Hub Vertex leftHub leaf pHub qHub mainHub)

inductive GridPattern where
  | separated | alternating | nested
  deriving DecidableEq

def figure : GridPattern → FigurePattern
  | .separated => .d0
  | .alternating => .d1
  | .nested => .d2

theorem figure_reversed (p : GridPattern) : (figure p).reversed := by
  cases p <;> simp [figure, FigurePattern.reversed]

abbrev Grid (k t : ℕ) := Fin k × Fin t → ℕ

def GridOrder {k t : ℕ} (p : GridPattern) (M : Grid k t) (x y : Fin t) (i j : Fin k) : Prop :=
  match p with
  | .separated => M (i,x) < M (j,x) ∧ M (j,x) < M (j,y) ∧ M (j,y) < M (i,y)
  | .alternating => M (i,x) < M (j,y) ∧ M (j,y) < M (j,x) ∧ M (j,x) < M (i,y)
  | .nested => M (i,x) < M (j,y) ∧ M (j,y) < M (i,y) ∧ M (i,y) < M (j,x)


private def pLabel {t : ℕ} (p : GridPattern) (x : Fin t) : ℚ :=
  match p with
  | .nested => 2 * (x.val : ℚ) - 2*t-2
  | _ => -3*(t : ℚ) - x.val -3

private def qLabel {t : ℕ} (p : GridPattern) (x : Fin t) : ℚ :=
  match p with
  | .nested => 2*(x.val : ℚ) - 2*t-1
  | _ => -(t : ℚ) - x.val -1

private def bridgeLabel (p : GridPattern) (t : ℕ) : ℚ :=
  match p with
  | .separated => -3*(t : ℚ)-2
  | _ => 0

private def pos {k t : ℕ} (M : Grid k t) (x : Fin t) (i : Fin k) : ℚ :=
  (M (i,x) : ℚ) + 1

private theorem p_below_bridge {t : ℕ} (p : GridPattern) (x : Fin t) :
    pLabel p x < bridgeLabel p t := by
  have ht : (x.val : ℚ) < t := by exact_mod_cast x.isLt
  have hx : (0 : ℚ) ≤ x.val := by positivity
  cases p <;> simp only [pLabel,bridgeLabel] <;> linarith

private theorem q_range {t : ℕ} (p : GridPattern) (x : Fin t) :
    qLabel p x < 0 := by
  have ht : (x.val : ℚ) < t := by exact_mod_cast x.isLt
  have hx : (0 : ℚ) ≤ x.val := by positivity
  have ht0 : (0 : ℚ) ≤ t := by positivity
  cases p <;> simp only [qLabel] <;> linarith

private theorem pp_range {t : ℕ} (p : GridPattern) (x : Fin t) : pLabel p x < 0 :=
  (p_below_bridge p x).trans_le (by
    have ht : (0 : ℚ) ≤ t := by positivity
    cases p <;> simp only [bridgeLabel] <;> linarith)

private theorem q_vs_bridge {t : ℕ} (p : GridPattern) (x : Fin t) :
    (if p = .separated then bridgeLabel p t < qLabel p x else qLabel p x < bridgeLabel p t) := by
  have ht : (x.val : ℚ) < t := by exact_mod_cast x.isLt
  have hx : (0 : ℚ) ≤ x.val := by positivity
  cases p <;> simp [qLabel,bridgeLabel] <;> linarith

private theorem p_vs_q {t : ℕ} (p : GridPattern) {x y : Fin t} (hp : p ≠ .nested) :
    pLabel p x < qLabel p y := by
  have hy : (y.val : ℚ) < t := by exact_mod_cast y.isLt
  have hx : (0 : ℚ) ≤ x.val := by positivity
  have ht : (0 : ℚ) ≤ t := by positivity
  cases p with
  | separated =>
    simp only [pLabel,qLabel]
    linarith
  | alternating =>
    simp only [pLabel,qLabel]
    linarith
  | nested => exact False.elim (hp rfl)

private theorem p_rev {t : ℕ} (p : GridPattern) {x y : Fin t} (hp : p ≠ .nested) (hxy : x < y) :
    pLabel p y < pLabel p x := by
  have hh : (x.val : ℚ) < y.val := by exact_mod_cast hxy
  cases p <;> simp_all [pLabel]

private theorem pq_nest {t : ℕ} (x : Fin t) : pLabel .nested x < qLabel .nested x := by
  simp only [pLabel,qLabel]
  linarith

private theorem qp_nest {t : ℕ} {x y : Fin t} (hxy : x < y) :
    qLabel .nested x < pLabel .nested y := by
  have hh : (x.val : ℚ)+1 ≤ y.val := by exact_mod_cast (show x.val+1 ≤ y.val from hxy)
  simp only [pLabel,qLabel]
  linarith

private theorem aux_inj {t : ℕ} (p : GridPattern) {x y : Fin t} {b c : Bool}
    (h : (if b then qLabel p x else pLabel p x) = (if c then qLabel p y else pLabel p y)) :
    b = c ∧ x = y := by
  have pNeQ (x y : Fin t) : pLabel p x ≠ qLabel p y := by
    by_cases hn : p = .nested
    · subst p
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact ne_of_lt ((pq_nest x).trans ((qp_nest hxy).trans (pq_nest y)))
      · exact ne_of_lt (pq_nest x)
      · exact ne_of_gt (qp_nest hyx)
    · exact ne_of_lt (p_vs_q p hn)
  cases b <;> cases c
  · refine ⟨rfl, Fin.ext ?_⟩
    have hh : (x.val : ℚ) = y.val := by
      have he : pLabel p x = pLabel p y := h
      cases p <;> simp only [pLabel] at he <;> linarith
    exact_mod_cast hh
  · exact False.elim (pNeQ x y h)
  · exact False.elim (pNeQ y x h.symm)
  · refine ⟨rfl, Fin.ext ?_⟩
    have hh : (x.val : ℚ) = y.val := by
      have he : qLabel p x = qLabel p y := h
      cases p <;> simp only [qLabel] at he <;> linarith
    exact_mod_cast hh

private def crossLabel {k t : ℕ} (p : GridPattern) (M : Grid k t) (x : Fin t) : Hub k → ℚ
  | .inl b => if b then qLabel p x else pLabel p x
  | .inr i => pos M x i

private theorem cross_inj {k t : ℕ} (p : GridPattern) (M : Grid k t)
    (hM : Function.Injective M) {x y : Fin t} {a b : Hub k}
    (h : crossLabel p M x a = crossLabel p M y b) : x = y ∧ a = b := by
  have haux (r : Bool) (x : Fin t) :
      crossLabel p M x (Sum.inl r) < 0 := by
    cases r
    · exact pp_range p x
    · exact q_range p x
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨rfl,rfl⟩ := aux_inj p h
      exact ⟨rfl,rfl⟩
    | inr b =>
      have hh := haux a x
      rw [h] at hh
      simp only [crossLabel,pos] at hh
      exact False.elim (not_lt_of_ge (by positivity) hh)
  | inr a =>
    cases b with
    | inl b =>
      have hh := haux b y
      rw [← h] at hh
      simp only [crossLabel,pos] at hh
      exact False.elim (not_lt_of_ge (by positivity) hh)
    | inr b =>
      have hm : M (a,x) = M (b,y) := by
        change (M (a,x) : ℚ)+1 = (M (b,y) : ℚ)+1 at h
        exact_mod_cast (add_right_cancel h)
      have hh := hM hm
      exact ⟨congrArg Prod.snd hh, congrArg Sum.inr (congrArg Prod.fst hh)⟩

private theorem bridge_ne_cross {k t : ℕ} (p : GridPattern) (M : Grid k t) (x : Fin t) (h : Hub k) :
    bridgeLabel p t ≠ crossLabel p M x h := by
  cases h with
  | inl b =>
    cases b
    · exact ne_of_gt (p_below_bridge p x)
    · have hq := q_vs_bridge p x
      by_cases hp : p = .separated
      · simpa [hp,crossLabel] using ne_of_lt (by simpa [hp] using hq)
      · simpa [crossLabel] using ne_of_gt (by simpa [hp] using hq)
  | inr i =>
    have hb : bridgeLabel p t ≤ 0 := by
      have ht : (0 : ℚ) ≤ t := by positivity
      cases p <;> simp only [bridgeLabel] <;> linarith
    exact ne_of_lt (hb.trans_lt (by change 0 < pos M x i; unfold pos; positivity))

private def hubBridge (k t : ℕ) : Sym2 (Vertex k t) :=
  s(leftHub pHub,leftHub qHub)

private def basePair {k t : ℕ} (p : GridPattern) (M : Grid k t) :
    Vertex k t → Vertex k t → Option ℚ
  | .inl a, .inl b => if s(a,b) = s(pHub,qHub) then some (bridgeLabel p t) else none
  | .inl a, .inr x => some (crossLabel p M x a)
  | .inr x, .inl a => some (crossLabel p M x a)
  | .inr _, .inr _ => none

private def base {k t : ℕ} (p : GridPattern) (M : Grid k t) : Graph (Vertex k t) :=
  Sym2.lift ⟨basePair p M, by
    intro x y
    cases x <;> cases y <;> simp [basePair, Sym2.eq_swap]⟩

@[simp] private theorem base_ll {k t : ℕ} (p : GridPattern) (M : Grid k t) (x y : Fin t) :
    base p M s(leaf x,leaf y) = none := rfl
@[simp] private theorem base_hl {k t : ℕ} (p : GridPattern) (M : Grid k t) (a : Hub k) (x : Fin t) :
    base p M s(leftHub a,leaf x) = some (crossLabel p M x a) := rfl
@[simp] private theorem base_lh {k t : ℕ} (p : GridPattern) (M : Grid k t) (a : Hub k) (x : Fin t) :
    base p M s(leaf x,leftHub a) = some (crossLabel p M x a) := rfl
@[simp] private theorem base_hh {k t : ℕ} (p : GridPattern) (M : Grid k t) (a b : Hub k) :
    base p M s(leftHub a,leftHub b) =
      if s(a,b) = s(pHub,qHub) then some (bridgeLabel p t) else none := rfl
@[simp] private theorem base_bridge {k t : ℕ} (p : GridPattern) (M : Grid k t) :
    base p M (hubBridge k t) = some (bridgeLabel p t) := by simp [hubBridge]

private theorem hub_key {k t : ℕ} {a b : Hub k}
    (h : s(a,b) = s(pHub,qHub)) : s(leftHub a,leftHub b) = hubBridge k t := by
  rcases Sym2.eq_iff.1 h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Sym2.eq_swap

private theorem present {k t : ℕ} (p : GridPattern) (M : Grid k t)
    {e : Sym2 (Vertex k t)} {z : ℚ} (h : base p M e = some z) :
    (e = hubBridge k t ∧ z = bridgeLabel p t) ∨
      ∃ a : Hub k, ∃ x : Fin t, e = s(leftHub a,leaf x) ∧ z = crossLabel p M x a := by
  induction e using Sym2.ind with
  | _ a b =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change (base p M s(leftHub a,leftHub b)) = some z at h
        rw [base_hh] at h
        split at h
        · exact Or.inl ⟨hub_key ‹_›,(Option.some.inj h).symm⟩
        · contradiction
      | inr x => exact Or.inr ⟨a,x,rfl,(Option.some.inj h).symm⟩
    | inr x =>
      cases b with
      | inl b => exact Or.inr ⟨b,x,Sym2.eq_swap,(Option.some.inj h).symm⟩
      | inr y => contradiction

private theorem base_valid {k t : ℕ} (p : GridPattern) (M : Grid k t) (hm : Function.Injective M) :
    Valid (base p M) := by
  constructor
  · intro a
    cases a with
    | inl a =>
      change base p M s(leftHub a,leftHub a) = none
      rw [base_hh]
      have h : s(a,a) ≠ s(pHub,qHub) := by
        intro hh
        obtain ⟨h1,h2⟩ | ⟨h1,h2⟩ := Sym2.eq_iff.1 hh
        · have hn : (pHub : Hub k) ≠ qHub := by simp [pHub,qHub]
          exact hn (h1.symm.trans h2)
        · have hn : (qHub : Hub k) ≠ pHub := by simp [pHub,qHub]
          exact hn (h1.symm.trans h2)
      simp [h]
    | inr x => rfl
  · intro e f z he hf
    rcases present p M he with ⟨he,hz⟩ | ⟨a,x,he,hz⟩ <;>
      rcases present p M hf with ⟨hf,hz'⟩ | ⟨b,y,hf,hz'⟩
    · exact he.trans hf.symm
    · exact False.elim (bridge_ne_cross p M y b (hz.symm.trans hz'))
    · exact False.elim (bridge_ne_cross p M x a (hz'.symm.trans hz))
    · obtain ⟨rfl,rfl⟩ := cross_inj p M hm (hz.symm.trans hz')
      exact he.trans hf.symm

private theorem base_triangle {k t : ℕ} (p : GridPattern) (M : Grid k t)
    {a b c : Vertex k t} {r s u : ℚ} (hab : base p M s(a,b) = some r)
    (hac : base p M s(a,c) = some s) (hbc : base p M s(b,c) = some u) :
    s(a,b) = hubBridge k t ∨ s(a,c) = hubBridge k t ∨ s(b,c) = hubBridge k t := by
  cases a <;> cases b <;> cases c <;>
    simp only [base, Sym2.lift_mk, basePair, reduceCtorEq] at hab hac hbc
  all_goals
    first
    | split at hab <;> try contradiction
      exact Or.inl (hub_key ‹_›)
    | split at hac <;> try contradiction
      exact Or.inr (Or.inl (hub_key ‹_›))
    | split at hbc <;> try contradiction
      exact Or.inr (Or.inr (hub_key ‹_›))

private theorem p_neighbor {k t : ℕ} (p : GridPattern) (M : Grid k t)
    {v : Vertex k t} {z : ℚ}
    (hv : base p M s(leftHub pHub,v) = some z) (hn : v ≠ leftHub qHub) :
    ∃ x : Fin t, v = leaf x := by
  cases v with
  | inr x => exact ⟨x,rfl⟩
  | inl a =>
    change base p M s(leftHub pHub,leftHub a) = some z at hv
    rw [base_hh] at hv
    split at hv
    · have h : s(pHub,a) = s(pHub,qHub) := ‹_›
      exact False.elim (hn (congrArg leftHub (Sym2.congr_right.1 h)))
    · contradiction

private theorem base_free {k t : ℕ} (p : GridPattern) (M : Grid k t) : Free (figure p) (base p M) := by
  refine ⟨?_⟩
  intro C
  have ha := base_triangle p M C.hAB C.hAV C.hBV
  have hb := base_triangle p M C.hAB C.hAW C.hBW
  have hc : s(C.a,C.b) = hubBridge k t := by
    have hav := C.av
    have haw := C.aw
    have hbv := C.bv
    have hbw := C.bw
    have hvw := C.vw
    have hab := C.ab
    rcases ha with h | h | h
    · exact h
    all_goals
      rcases hb with g | g | g
      · exact g
      all_goals
        have hbad := Sym2.eq_iff.1 (h.trans g.symm)
        exfalso
        aesop
  have hlabel : C.labAB = bridgeLabel p t := by
    have hh := C.hAB
    rw [hc,base_bridge] at hh
    exact (Option.some.inj hh).symm
  rcases Sym2.eq_iff.1 hc with ⟨hA,hB⟩ | ⟨hA,hB⟩
  · have hh := C.hAV
    rw [hA] at hh
    obtain ⟨x,hx⟩ := p_neighbor p M hh (fun he => C.bv (hB.trans he.symm))
    have hsp : C.labAV = pLabel p x := by
      rw [hx,base_hl] at hh
      exact (Option.some.inj hh).symm
    linarith [C.smallest,p_below_bridge p x]
  · have hh := C.hBV
    rw [hB] at hh
    obtain ⟨x,hx⟩ := p_neighbor p M hh (fun he => C.av (hA.trans he.symm))
    have hsp : C.labBV = pLabel p x := by
      rw [hx,base_hl] at hh
      exact (Option.some.inj hh).symm
    linarith [C.center_lt_bv,p_below_bridge p x]

private theorem low_witness {k t : ℕ} (p : GridPattern) (M : Grid k t)
    {x y : Fin t} (hxy : x ≠ y) {i j : Fin k} (hij : i ≠ j)
    (hgrid : GridOrder p M x y i j) {z : ℚ} (hz : z ≤ 0) :
    Nonempty (Copy (figure p) (insertEdge (base p M) s(leaf x,leaf y) z)) := by
  have hkeep := EdgeOrderedDiamond.extends_insert (base_ll p M x y) z
  have ho : Wings (figure p) (pos M x i) (pos M x j) (pos M y j) (pos M y i) := by
    cases p <;> simp only [GridOrder,figure,Wings,pos,add_lt_add_iff_right,
      Nat.cast_lt] at hgrid ⊢ <;> exact hgrid
  exact ⟨{
    a := leaf x, b := leaf y, v := leftHub (mainHub i), w := leftHub (mainHub j)
    ab := by simpa [leaf] using hxy
    av := by simp [leaf,leftHub], aw := by simp [leaf,leftHub]
    bv := by simp [leaf,leftHub], bw := by simp [leaf,leftHub]
    vw := by simpa [leftHub,mainHub] using hij
    labAB := z, labAV := pos M x i, labAW := pos M x j
    labBW := pos M y j, labBV := pos M y i
    hAB := by simp [insertEdge]
    hAV := hkeep (base_lh p M (mainHub i) x)
    hAW := hkeep (base_lh p M (mainHub j) x)
    hBW := hkeep (base_lh p M (mainHub j) y)
    hBV := hkeep (base_lh p M (mainHub i) y)
    smallest := hz.trans_lt (by unfold pos; positivity)
    wingOrder := ho
    }⟩

private theorem high_witness {k t : ℕ} (p : GridPattern) (M : Grid k t)
    {x y : Fin t} (hxy : x < y) {z : ℚ} (hz : 0 < z) :
    Nonempty (Copy (figure p) (insertEdge (base p M) s(leaf x,leaf y) z)) := by
  have hkeep := EdgeOrderedDiamond.extends_insert (base_ll p M x y) z
  by_cases hp : p = .nested
  · subst p
    have hq : qLabel .nested y < bridgeLabel .nested t := by
      simpa using q_vs_bridge .nested y
    exact ⟨{
      a := leaf x, b := leftHub pHub, v := leftHub qHub, w := leaf y
      ab := by simp [leaf,leftHub], av := by simp [leaf,leftHub]
      aw := by simpa [leaf] using hxy.ne
      bv := by simp [leftHub,pHub,qHub], bw := by simp [leaf,leftHub]
      vw := by simp [leaf,leftHub]
      labAB := pLabel .nested x, labAV := qLabel .nested x, labAW := z
      labBW := pLabel .nested y, labBV := bridgeLabel .nested t
      hAB := hkeep (base_lh .nested M pHub x)
      hAV := hkeep (base_lh .nested M qHub x)
      hAW := by simp [insertEdge]
      hBW := hkeep (base_hl .nested M pHub y)
      hBV := hkeep (base_bridge .nested M)
      smallest := pq_nest x
      wingOrder := ⟨qp_nest hxy,(pq_nest y).trans hq,hz⟩
      }⟩
  · have ho : Wings (figure p) (pLabel p x) (bridgeLabel p t) (qLabel p y) z := by
      cases p
      · exact ⟨p_below_bridge _ _,by simpa using q_vs_bridge .separated y,
          (q_range _ _).trans hz⟩
      · exact ⟨p_vs_q .alternating (by decide),by simpa using q_vs_bridge .alternating y,hz⟩
      · contradiction
    exact ⟨{
      a := leftHub pHub, b := leaf y, v := leaf x, w := leftHub qHub
      ab := by simp [leaf,leftHub], av := by simp [leaf,leftHub]
      aw := by simp [leftHub,pHub,qHub]
      bv := by simpa [leaf] using hxy.ne.symm
      bw := by simp [leaf,leftHub], vw := by simp [leaf,leftHub]
      labAB := pLabel p y, labAV := pLabel p x, labAW := bridgeLabel p t
      labBW := qLabel p y, labBV := z
      hAB := hkeep (base_hl p M pHub y)
      hAV := hkeep (base_hl p M pHub x)
      hAW := hkeep (base_bridge p M)
      hBW := hkeep (base_lh p M qHub y)
      hBV := by simp [insertEdge, Sym2.eq_swap]
      smallest := p_rev p hp hxy
      wingOrder := ho
      }⟩

private theorem base_witness {k t : ℕ} (p : GridPattern) (M : Grid k t)
    (hm : ∀ x y, x ≠ y → ∃ i j, i ≠ j ∧ (GridOrder p M x y i j ∨ GridOrder p M y x i j))
    {x y : Fin t} (hxy : x ≠ y) (z : ℚ) :
    Nonempty (Copy (figure p) (insertEdge (base p M) s(leaf x,leaf y) z)) := by
  by_cases hz : z ≤ 0
  · obtain ⟨i,j,hij,h | h⟩ := hm x y hxy
    · exact low_witness p M hxy hij h hz
    · rw [Sym2.eq_swap]
      exact low_witness p M hxy.symm hij h hz
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact high_witness p M h (lt_of_not_ge hz)
    · rw [Sym2.eq_swap]
      exact high_witness p M h (lt_of_not_ge hz)

private theorem card_of_independent {k t : ℕ} (G : Graph (Vertex k t))
    (hind : ∀ x y : Fin t, G s(leaf x,leaf y) = none) :
    (edgeFinset G).card ≤ (k+2)*(k+2+t) := by
  let f : Hub k × Vertex k t → Sym2 (Vertex k t) := fun p => s(leftHub p.1,p.2)
  have he : edgeFinset G ⊆ Finset.univ.image f := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      cases a with
      | inl i => exact Finset.mem_image.2 ⟨(i,b), Finset.mem_univ _,rfl⟩
      | inr x =>
        cases b with
        | inl i => exact Finset.mem_image.2 ⟨(i,leaf x),Finset.mem_univ _,Sym2.eq_swap⟩
        | inr y => exact False.elim (EdgeOrderedDiamond.mem_edgeFinset.1 h (hind x y))
  calc
    (edgeFinset G).card ≤ (Finset.univ.image f).card := Finset.card_le_card he
    _ ≤ (Finset.univ : Finset (Hub k × Vertex k t)).card := Finset.card_image_le
    _ = _ := by simp [Hub,Vertex,Nat.add_comm, Nat.add_left_comm]

theorem family_upper_of_grid (p : GridPattern) (k t : ℕ)
    (hgrid_exists : ∃ M : Grid k t, Function.Injective M ∧
      ∀ x y, x ≠ y → ∃ i j, i ≠ j ∧ (GridOrder p M x y i j ∨ GridOrder p M y x i j)) :
    ∃ G : Graph (Vertex k t), Free (figure p) G ∧ EverySemi (figure p) G ∧
      (edgeFinset G).card ≤ (k+2)*(k+2+t) := by
  classical
  obtain ⟨M,hM,hgrid⟩ := hgrid_exists
  let Good (G : Graph (Vertex k t)) : Prop :=
    Valid G ∧ Free (figure p) G ∧ Extends (base p M) G ∧ ∀ x y : Fin t, G s(leaf x,leaf y) = none
  let maxEdges := (k+2)*(k+2+t)
  let S := (Finset.range (maxEdges+1)).filter fun n =>
    ∃ G : Graph (Vertex k t), Good G ∧ (edgeFinset G).card = n
  have hm (G : Graph (Vertex k t)) (hg : Good G) : (edgeFinset G).card ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ⟨G,hg,rfl⟩⟩
    exact Nat.lt_succ_of_le (card_of_independent G hg.2.2.2)
  have h0 : Good (base p M) :=
    ⟨base_valid p M hM,base_free p M,(by intro e z h; exact h),base_ll p M⟩
  have hn : S.Nonempty := ⟨_,hm _ h0⟩
  obtain ⟨G,hg,hC⟩ := (Finset.mem_filter.1 (Finset.max'_mem S hn)).2
  obtain ⟨hv,hf,he,hi⟩ := hg
  refine ⟨G,hf,⟨hv,?_⟩,card_of_independent G hi⟩
  intro a b hab hmab z hz
  suffices hh : Nonempty (Copy (figure p) (insertEdge G s(a,b) z)) by
    obtain ⟨C⟩ := hh
    exact ⟨C, uses_of_free hf C⟩
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      let G' := insertEdge G s(leftHub a,leftHub b) z
      by_contra! hncopy
      have hf' : Free (figure p) G' := hncopy
      have hv' : Valid G' := EdgeOrderedDiamond.valid_insert hv hab hz
      have he' : Extends (base p M) G' := by
        intro e w hh
        exact EdgeOrderedDiamond.extends_insert hmab z (he hh)
      have hi' (x y : Fin t) : G' s(leaf x,leaf y) = none := by
        have hh : s(leaf x,leaf y) ≠ s(leftHub a,leftHub b) := by simp [leaf,leftHub]
        simp [G',insertEdge,hh,hi]
      have hgood : Good G' := ⟨hv',hf',he',hi'⟩
      have hc' := Finset.le_max' S _ (hm G' hgood)
      have hinc : (edgeFinset G').card = (edgeFinset G).card+1 :=
        EdgeOrderedDiamond.card_insert hmab z
      omega
    | inr y =>
      have hpresent := he (base_hl p M a y)
      change G s(leftHub a,leaf y) = none at hmab
      rw [hmab] at hpresent
      contradiction
  | inr x =>
    cases b with
    | inl b =>
      have hpresent := he (base_lh p M b x)
      change G s(leaf x,leftHub b) = none at hmab
      rw [hmab] at hpresent
      contradiction
    | inr y =>
      have hxy : x ≠ y := by simpa using hab
      obtain ⟨C⟩ := base_witness p M hgrid hxy z
      exact ⟨C.mono (EdgeOrderedDiamond.insert_mono he _ _)⟩

end OrderedDiamondFamily

