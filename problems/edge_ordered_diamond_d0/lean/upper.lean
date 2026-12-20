module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-! A permutation construction for saturation at every insertion position. -/

@[expose] public section


namespace EdgeOrderedDiamond

open scoped Sym2

/-- A rational label on each present unordered edge; absent pairs have no label. -/
abbrev Graph (V : Type*) := Sym2 V → Option ℚ

def Valid {V : Type*} (G : Graph V) : Prop :=
  (∀ a, G s(a,a) = none) ∧ (∀ ⦃e f z⦄, G e = some z → G f = some z → e = f)

/-- An order-preserving (not necessarily induced) copy of the diamond D₀. -/
structure Copy {V : Type*} (G : Graph V) where
  a : V
  b : V
  c : V
  d : V
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  r : ℚ
  s' : ℚ
  t : ℚ
  u : ℚ
  v : ℚ
  hAB : G s(a,b) = some r
  hAC : G s(a,c) = some s'
  hAD : G s(a,d) = some t
  hBD : G s(b,d) = some u
  hBC : G s(b,c) = some v
  rs : r < s'
  st : s' < t
  tu : t < u
  uv : u < v

def Free {V : Type*} (G : Graph V) : Prop := IsEmpty (Copy G)

def Extends {V : Type*} (G H : Graph V) : Prop :=
  ∀ ⦃e z⦄, G e = some z → H e = some z

def Copy.mono {V : Type*} {G H : Graph V} (h : Extends G H)
    (C : Copy G) : Copy H :=
  { C with hAB := h C.hAB, hAC := h C.hAC, hAD := h C.hAD,
           hBD := h C.hBD, hBC := h C.hBC }

def insertEdge {V : Type*} [DecidableEq V] (G : Graph V) (e : Sym2 V) (z : ℚ) : Graph V :=
  fun f => if f = e then some z else G f

theorem extends_insert {V : Type*} [DecidableEq V] {G : Graph V} {e : Sym2 V}
    (h : G e = none) (z : ℚ) : Extends G (insertEdge G e z) := by
  intro f w hw
  by_cases hf : f = e
  · subst f
    simp [h] at hw
  · simpa [insertEdge, hf] using hw

theorem insert_mono {V : Type*} [DecidableEq V] {G H : Graph V}
    (h : Extends G H) (e : Sym2 V) (z : ℚ) :
    Extends (insertEdge G e z) (insertEdge H e z) := by
  intro f w hw
  by_cases hf : f = e
  · simpa [insertEdge, hf] using hw
  · simp only [insertEdge, hf, ite_false] at hw ⊢
    exact h hw

theorem valid_insert {V : Type*} [DecidableEq V] {G : Graph V}
    (hG : Valid G) {a b : V} (hab : a ≠ b) {z : ℚ}
    (hz : ∀ e, G e ≠ some z) : Valid (insertEdge G s(a,b) z) := by
  constructor
  · intro x
    have hh : s(x,x) ≠ s(a,b) := by
      rw [ne_eq, Sym2.eq_iff]
      aesop
    simp [insertEdge, hh, hG.1]
  · intro e f w he hf
    by_cases h1 : e = s(a,b) <;> by_cases h2 : f = s(a,b)
    · exact h1.trans h2.symm
    · simp [insertEdge, h1, h2] at he hf
      exact False.elim (hz f (by simpa [he] using hf))
    · simp [insertEdge, h1, h2] at he hf
      exact False.elim (hz e (by simpa [hf] using he))
    · exact hG.2 (by simpa [insertEdge, h1] using he) (by simpa [insertEdge, h2] using hf)

def edgeFinset {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => G e ≠ none

@[simp] theorem mem_edgeFinset {V : Type*} [Fintype V] [DecidableEq V] {G : Graph V} {e : Sym2 V} :
    e ∈ edgeFinset G ↔ G e ≠ none := by simp [edgeFinset]

theorem card_insert {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V}
    {e : Sym2 V} (h : G e = none) (z : ℚ) :
    (edgeFinset (insertEdge G e z)).card = (edgeFinset G).card + 1 := by
  have he : e ∉ edgeFinset G := by simp [h]
  have hs : edgeFinset (insertEdge G e z) = insert e (edgeFinset G) := by
    ext f
    by_cases hf : f = e <;> simp [insertEdge, hf, Finset.mem_insert]
  rw [hs, Finset.card_insert_of_notMem he]

abbrev Hub (k : ℕ) := Bool ⊕ Fin k
abbrev Vertex (k t : ℕ) := Hub k ⊕ Fin t

def leftHub {k t : ℕ} (a : Hub k) : Vertex k t := Sum.inl a
def leaf {k t : ℕ} (x : Fin t) : Vertex k t := Sum.inr x
def pHub {k : ℕ} : Hub k := Sum.inl false
def qHub {k : ℕ} : Hub k := Sum.inl true
def mainHub {k : ℕ} (a : Fin k) : Hub k := Sum.inr a

def pLabel {t : ℕ} (x : Fin t) : ℚ := (x.val : ℚ) - 2 * t - 2
def qLabel {t : ℕ} (x : Fin t) : ℚ := (x.val : ℚ) - t
def bridgeLabel (t : ℕ) : ℚ := -(t : ℚ) - 1
def mainNat {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) (x : Fin t) (i : Fin k) : ℕ :=
  k * x.val + (σ x i).val + 1
def mainLabel {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) (x : Fin t) (i : Fin k) : ℚ :=
  mainNat σ x i
def crossLabel {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) (x : Fin t) : Hub k → ℚ
  | .inl false => pLabel x
  | .inl true => qLabel x
  | .inr i => mainLabel σ x i

/-- The bipartite graph of column permutations plus the auxiliary hub edge. -/
def basePair {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) :
    Vertex k t → Vertex k t → Option ℚ
  | .inl h, .inl i => if s(h,i) = s(pHub,qHub) then some (bridgeLabel t) else none
  | .inl h, .inr x => some (crossLabel σ x h)
  | .inr x, .inl h => some (crossLabel σ x h)
  | .inr _, .inr _ => none

def base {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) : Graph (Vertex k t) :=
  Sym2.lift ⟨basePair σ, by
    intro x y
    cases x <;> cases y <;> simp [basePair, Sym2.eq_swap]⟩

@[simp] theorem base_ll {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) (x y : Fin t) :
    base σ s(leaf x,leaf y) = none := rfl

@[simp] private theorem base_hl {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k))
    (h : Hub k) (x : Fin t) : base σ s(leftHub h,leaf x) = some (crossLabel σ x h) := rfl

@[simp] private theorem base_lh {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k))
    (h : Hub k) (x : Fin t) : base σ s(leaf x,leftHub h) = some (crossLabel σ x h) := rfl

@[simp] private theorem base_hh {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) (h i : Hub k) :
    base σ s(leftHub h,leftHub i) =
      if s(h,i) = s(pHub,qHub) then some (bridgeLabel t) else none := rfl

private theorem p_range {t : ℕ} (x : Fin t) : pLabel x < bridgeLabel t := by
  have hx : (x.val : ℚ) < t := by exact_mod_cast x.isLt
  simp [pLabel, bridgeLabel]
  linarith

private theorem q_range {t : ℕ} (x : Fin t) : bridgeLabel t < qLabel x ∧ qLabel x < 0 := by
  have hx : (x.val : ℚ) < t := by exact_mod_cast x.isLt
  have h0 : (0 : ℚ) ≤ x.val := by positivity
  constructor <;> simp only [qLabel, bridgeLabel] <;> linarith

private theorem main_pos {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) (x : Fin t) (i : Fin k) :
    0 < mainLabel σ x i := by
  simp [mainLabel, mainNat]
  positivity

private theorem main_between {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k))
    {x y : Fin t} (hxy : x < y) (i j : Fin k) : mainLabel σ x i < mainLabel σ y j := by
  have h : x.val + 1 ≤ y.val := hxy
  have hm := Nat.mul_le_mul_left k h
  have hi := (σ x i).isLt
  change (mainNat σ x i : ℚ) < (mainNat σ y j : ℚ)
  exact_mod_cast (show mainNat σ x i < mainNat σ y j by
    simp only [mainNat, Nat.mul_add, Nat.mul_one] at hm ⊢
    omega)

private theorem main_same {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) (x : Fin t) (i j : Fin k) :
    mainLabel σ x i < mainLabel σ x j ↔ σ x i < σ x j := by
  change ((mainNat σ x i : ℕ) : ℚ) < mainNat σ x j ↔
    (σ x i).val < (σ x j).val
  simp [mainNat]

private theorem cross_inj {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k))
    {x y : Fin t} {h i : Hub k} (heq : crossLabel σ x h = crossLabel σ y i) :
    x = y ∧ h = i := by
  have hb : bridgeLabel t < 0 := by
    have ht : (0 : ℚ) ≤ t := by positivity
    unfold bridgeLabel
    linarith
  rcases h with (h|h) <;> rcases i with (i|i)
  · cases h <;> cases i <;> simp [crossLabel] at heq
    · exact ⟨Fin.ext (by exact_mod_cast (show (x.val : ℚ) = y.val by
        unfold pLabel at heq; linarith)), rfl⟩
    · linarith [p_range x, (q_range y).1]
    · linarith [(q_range x).1, p_range y]
    · exact ⟨Fin.ext (by exact_mod_cast (show (x.val : ℚ) = y.val by
        unfold qLabel at heq; linarith)), rfl⟩
  · cases h <;> simp [crossLabel] at heq
    · linarith [p_range x, main_pos σ y i]
    · linarith [(q_range x).2, main_pos σ y i]
  · cases i <;> simp [crossLabel] at heq
    · linarith [p_range y, main_pos σ x h]
    · linarith [(q_range y).2, main_pos σ x h]
  · simp only [crossLabel] at heq
    have ex : x = y := by
      rcases lt_trichotomy x y with hxy | ex | hyx
      · exact False.elim ((main_between σ hxy h i).ne heq)
      · exact ex
      · exact False.elim ((main_between σ hyx i h).ne heq.symm)
    subst y
    have hz : σ x h = σ x i := by
      rcases lt_trichotomy (σ x h) (σ x i) with hh | hz | hh
      · exact False.elim (((main_same σ x h i).2 hh).ne heq)
      · exact hz
      · exact False.elim (((main_same σ x i h).2 hh).ne heq.symm)
    exact ⟨rfl, congrArg Sum.inr ((σ x).injective hz)⟩

private theorem cross_not_bridge {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k))
    (x : Fin t) (h : Hub k) : crossLabel σ x h ≠ bridgeLabel t := by
  have hb : bridgeLabel t < 0 := by
    have ht : (0 : ℚ) ≤ t := by positivity
    unfold bridgeLabel
    linarith
  rcases h with (h|h)
  · cases h
    · exact (p_range x).ne
    · exact (q_range x).1.ne.symm
  · exact (lt_trans hb (main_pos σ x h)).ne.symm

private theorem hub_key {k t : ℕ} {h i : Hub k}
    (he : s(h,i) = s(pHub,qHub)) :
    s(leftHub h,leftHub i) = (s(leftHub pHub,leftHub qHub) : Sym2 (Vertex k t)) := by
  rcases Sym2.eq_iff.1 he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Sym2.eq_swap

theorem base_valid {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) : Valid (base σ) := by
  constructor
  · intro a
    cases a with
    | inl h =>
      have hn : s(h,h) ≠ s(pHub,qHub) := by
        simp only [ne_eq, Sym2.eq_iff]
        have hpq : (pHub : Hub k) ≠ qHub := by simp [pHub,qHub]
        aesop
      simp [base, basePair, hn]
    | inr x => rfl
  · intro e f z
    induction e using Sym2.ind with
    | _ a b =>
      induction f using Sym2.ind with
      | _ c d =>
        intro h1 h2
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp only [base, Sym2.lift_mk, basePair, Option.some.injEq, reduceCtorEq] at h1 h2
        all_goals
          first
          | split at h1 <;> try contradiction
            rename_i hAB
            split at h2 <;> try contradiction
            rename_i hCD
            exact (hub_key (t:=t) hAB).trans (hub_key (t:=t) hCD).symm
          | split at h1 <;> try contradiction
            simp only [Option.some.injEq] at h1
            exact False.elim ((cross_not_bridge σ _ _) (h2.trans h1.symm))
          | split at h2 <;> try contradiction
            simp only [Option.some.injEq] at h2
            exact False.elim ((cross_not_bridge σ _ _) (h1.trans h2.symm))
          | obtain ⟨rfl,rfl⟩ := cross_inj σ (h1.trans h2.symm)
            first | rfl | exact Sym2.eq_swap

end EdgeOrderedDiamond

namespace EdgeOrderedDiamond

open scoped Sym2

def hubBridge (k t : ℕ) : Sym2 (Vertex k t) := s(leftHub pHub,leftHub qHub)

private theorem base_triangle {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k))
    {a b c : Vertex k t} {r s' u : ℚ}
    (hab : base σ s(a,b) = some r)
    (hac : base σ s(a,c) = some s')
    (hbc : base σ s(b,c) = some u) :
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

private theorem base_hub_pair {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k))
    {a b : Hub k} {r : ℚ} (h : base σ s(leftHub a,leftHub b) = some r) :
    s(a,b) = s(pHub,qHub) ∧ r = bridgeLabel t := by
  rw [base_hh] at h
  split at h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩
  · contradiction

theorem base_free {k t : ℕ} (σ : Fin t → Equiv.Perm (Fin k)) : Free (base σ) := by
  refine ⟨?_⟩
  rintro ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,r,s',u,v,w,eAB,eAC,eAD,eBD,eBC,hrs,hsu,huv,hvw⟩
  have ha := base_triangle σ eAB eAC eBC
  have hb := base_triangle σ eAB eAD eBD
  have hd : s(a,b) = hubBridge k t := by
    rcases ha with h | h | h
    · exact h
    all_goals
      rcases hb with g | g | g
      · exact g
      all_goals
        have hbad := Sym2.eq_iff.1 (h.trans g.symm)
        exfalso
        aesop
  rcases Sym2.eq_iff.1 hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hre := (base_hub_pair σ eAB).2
    cases c with
    | inl z =>
        have he := (base_hub_pair σ eAC).1
        exact hac (by
          change Sum.inl pHub = Sum.inl z
          have hpq : (pHub : Hub k) ≠ qHub := by simp [pHub,qHub]
          rcases Sym2.eq_iff.1 he with ⟨_,hz⟩ | ⟨h0,_⟩
          · exfalso
            exact hbc (by simp [hz, leftHub])
          · exact False.elim (hpq h0))
    | inr x =>
        have hs' : s' = pLabel x := by
          change some (pLabel x) = some s' at eAC
          exact (Option.some.inj eAC).symm
        linarith [p_range x]
  · have hre := (base_hub_pair σ eAB).2
    cases c with
    | inl z =>
        have he := (base_hub_pair σ eBC).1
        have hpq : (pHub : Hub k) ≠ qHub := by simp [pHub,qHub]
        rcases Sym2.eq_iff.1 he with ⟨_,hz⟩ | ⟨h0,_⟩
        · exact hac (by simp [hz, leftHub])
        · exact hpq h0
    | inr x =>
        have hw : w = pLabel x := by
          change some (pLabel x) = some w at eBC
          exact (Option.some.inj eBC).symm
        linarith [p_range x]

private theorem inversion {k : ℕ} {p q : Equiv.Perm (Fin k)} (hpq : p ≠ q) :
    ∃ i j, p i < p j ∧ q j < q i := by
  by_contra! h
  let f : Equiv.Perm (Fin k) := p.symm.trans q
  have hmon : Monotone f := by
    intro x y hxy
    rcases lt_or_eq_of_le hxy with hxy | rfl
    · exact h (p.symm x) (p.symm y) (by simpa using hxy)
    · exact le_rfl
  have hf := (Equiv.Perm.monotone_iff f).1 hmon
  apply hpq
  ext i
  have hfi := DFunLike.congr_fun hf (p i)
  simpa [f, Equiv.Perm.one_def] using congrArg Fin.val hfi.symm

private theorem base_witness_of_lt {k t : ℕ} {σ : Fin t → Equiv.Perm (Fin k)}
    (hσ : Function.Injective σ) {x y : Fin t} (hxy : x < y) (z : ℚ) :
    Nonempty (Copy (insertEdge (base σ) s(leaf x,leaf y) z)) := by
  have hkeep := extends_insert (base_ll σ x y) z
  by_cases hz : z ≤ 0
  · obtain ⟨i,j,hij,hji⟩ := inversion (fun h => hxy.ne (hσ h))
    have nij : i ≠ j := by
      intro he
      simp [he] at hij
    let a : Vertex k t := leaf x
    let b : Vertex k t := leaf y
    let c : Vertex k t := leftHub (mainHub i)
    let d : Vertex k t := leftHub (mainHub j)
    refine ⟨{
        a := a, b := b, c := c, d := d,
        ab := by simpa [a,b,leaf] using hxy.ne,
        ac := by simp [a,c,leaf,leftHub], ad := by simp [a,d,leaf,leftHub],
        bc := by simp [b,c,leaf,leftHub], bd := by simp [b,d,leaf,leftHub],
        cd := by simpa [c,d,leftHub,mainHub] using nij,
        r := z, s' := mainLabel σ x i, t := mainLabel σ x j,
        u := mainLabel σ y j, v := mainLabel σ y i,
        hAB := by simp [a,b,insertEdge],
        hAC := hkeep (base_lh σ (mainHub i) x),
        hAD := hkeep (base_lh σ (mainHub j) x),
        hBD := hkeep (base_lh σ (mainHub j) y),
        hBC := hkeep (base_lh σ (mainHub i) y),
        rs := lt_of_le_of_lt hz (main_pos σ x i),
        st := (main_same σ x i j).2 hij,
        tu := main_between σ hxy j j,
        uv := (main_same σ y j i).2 hji }⟩
  · let a : Vertex k t := leftHub pHub
    let b : Vertex k t := leaf x
    let c : Vertex k t := leaf y
    let d : Vertex k t := leftHub qHub
    have hxy' : (x.val : ℚ) < y.val := by exact_mod_cast hxy
    refine ⟨{
        a := a, b := b, c := c, d := d,
        ab := by simp [a,b,leaf,leftHub], ac := by simp [a,c,leaf,leftHub],
        ad := by simp [a,d,leftHub,pHub,qHub],
        bc := by simpa [b,c,leaf] using hxy.ne,
        bd := by simp [b,d,leaf,leftHub], cd := by simp [c,d,leaf,leftHub],
        r := pLabel x, s' := pLabel y, t := bridgeLabel t,
        u := qLabel x, v := z,
        hAB := hkeep (base_hl σ pHub x),
        hAC := hkeep (base_hl σ pHub y),
        hAD := hkeep (by simp [a,d]),
        hBD := hkeep (base_lh σ qHub x),
        hBC := by simp [b,c,insertEdge],
        rs := by unfold pLabel; linarith,
        st := p_range y,
        tu := (q_range x).1,
        uv := lt_trans (q_range x).2 (lt_of_not_ge hz) }⟩

theorem base_witness {k t : ℕ} {σ : Fin t → Equiv.Perm (Fin k)}
    (hσ : Function.Injective σ) {x y : Fin t} (hxy : x ≠ y) (z : ℚ) :
    Nonempty (Copy (insertEdge (base σ) s(leaf x,leaf y) z)) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact base_witness_of_lt hσ h z
  · rw [Sym2.eq_swap]
    exact base_witness_of_lt hσ h z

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
        | inr y => exact False.elim (mem_edgeFinset.1 h (hind x y))
  calc
    (edgeFinset G).card ≤ (Finset.univ.image f).card := Finset.card_le_card he
    _ ≤ (Finset.univ : Finset (Hub k × Vertex k t)).card := Finset.card_image_le
    _ = _ := by simp [Hub,Vertex,Nat.add_comm, Nat.add_left_comm]

def Saturated {V : Type*} [DecidableEq V] (G : Graph V) : Prop :=
  Valid G ∧ Free G ∧ ∀ a b : V, a ≠ b → G s(a,b) = none →
    ∀ z : ℚ, (∀ e, G e ≠ some z) → Nonempty (Copy (insertEdge G s(a,b) z))

/-- Greedily complete the auxiliary construction without adding any edge between two leaves. -/
theorem all_positions_upper (k t : ℕ) (hkt : t ≤ k.factorial) :
    ∃ G : Graph (Vertex k t), Saturated G ∧ (edgeFinset G).card ≤ (k+2)*(k+2+t) := by
  classical
  have hp : Fintype.card (Fin t) ≤ Fintype.card (Equiv.Perm (Fin k)) := by
    simpa [Fintype.card_perm] using hkt
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le hp
  let Good (G : Graph (Vertex k t)) : Prop :=
    Valid G ∧ Free G ∧ Extends (base σ) G ∧ ∀ x y : Fin t, G s(leaf x,leaf y) = none
  let maxEdges := (k+2)*(k+2+t)
  let S := (Finset.range (maxEdges+1)).filter fun n =>
    ∃ G : Graph (Vertex k t), Good G ∧ (edgeFinset G).card = n
  have hm (G : Graph (Vertex k t)) (hg : Good G) : (edgeFinset G).card ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ⟨G,hg,rfl⟩⟩
    exact Nat.lt_succ_of_le (card_of_independent G hg.2.2.2)
  have h0 : Good (base σ) :=
    ⟨base_valid σ,base_free σ,(by intro e z h; exact h),base_ll σ⟩
  have hn : S.Nonempty := ⟨_,hm _ h0⟩
  obtain ⟨G,hg,hC⟩ := (Finset.mem_filter.1 (Finset.max'_mem S hn)).2
  obtain ⟨hv,hf,he,hi⟩ := hg
  refine ⟨G, ⟨hv,hf,?_⟩, card_of_independent G hi⟩
  intro a b hab hmab z hz
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      let G' := insertEdge G s(leftHub a,leftHub b) z
      by_contra! hncopy
      have hf' : Free G' := hncopy
      have hv' : Valid G' := valid_insert hv hab hz
      have he' : Extends (base σ) G' := by
        intro e w hh
        exact extends_insert hmab z (he hh)
      have hi' (x y : Fin t) : G' s(leaf x,leaf y) = none := by
        have hh : s(leaf x,leaf y) ≠ s(leftHub a,leftHub b) := by
          simp [leaf,leftHub]
        simp [G',insertEdge,hh,hi]
      have hgood : Good G' := ⟨hv',hf',he',hi'⟩
      have hc' := Finset.le_max' S _ (hm G' hgood)
      have hinc : (edgeFinset G').card = (edgeFinset G).card+1 := card_insert hmab z
      omega
    | inr y =>
      have hpresent := he (base_hl σ a y)
      change G s(leftHub a,leaf y) = none at hmab
      rw [hmab] at hpresent
      contradiction
  | inr x =>
    cases b with
    | inl b =>
      have hpresent := he (base_lh σ b x)
      change G s(leaf x,leftHub b) = none at hmab
      rw [hmab] at hpresent
      contradiction
    | inr y =>
      have hxy : x ≠ y := by simpa using hab
      obtain ⟨C⟩ := base_witness σ.injective hxy z
      exact ⟨C.mono (insert_mono he _ _)⟩

end EdgeOrderedDiamond
