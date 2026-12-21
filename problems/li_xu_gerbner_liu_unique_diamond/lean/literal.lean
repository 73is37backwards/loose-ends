module

public import problems.li_xu_gerbner_liu_unique_diamond.lean.classification
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

/-! Literal non-induced diamond subgraphs and the exact local copy count. -/

@[expose] public section

namespace UniqueDiamond

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem mem_commonNbrs' (G : SimpleGraph V) [DecidableRel G.Adj] {x y z : V} :
    z ∈ commonNbrs G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [commonNbrs]

/-- The selected edge joins x and y. Guarded to exclude loops even on x=y. -/
def NewEdge (x y a b : V) : Prop :=
  a ≠ b ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))

def insertEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ NewEdge x y a b
  symm := ⟨by
    intro a b h
    rcases h with h | ⟨hab, h | h⟩
    · exact Or.inl (G.adj_symm h)
    · exact Or.inr ⟨hab.symm, Or.inr ⟨h.2, h.1⟩⟩
    · exact Or.inr ⟨hab.symm, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    intro a h
    rcases h with h | ⟨h, _⟩
    · exact G.irrefl h
    · exact h rfl⟩

omit [Fintype V] in
theorem insertEdge_swap (G : SimpleGraph V) (x y : V) :
    insertEdge G x y = insertEdge G y x := by
  apply SimpleGraph.ext
  funext a b
  apply propext
  change (G.Adj a b ∨ NewEdge x y a b) ↔ (G.Adj a b ∨ NewEdge y x a b)
  unfold NewEdge
  tauto

omit [Fintype V] [DecidableEq V] in
theorem inserted_adj (G : SimpleGraph V) {x y : V} (h : x ≠ y) :
    (insertEdge G x y).Adj x y :=
  Or.inr ⟨h, Or.inl ⟨rfl,rfl⟩⟩

/-- Two unordered pairs, with ordered ROLES. There is no condition on the
    edge between tips. Each valid key describes one chosen five-edge subset. -/
def IsCopy (G : SimpleGraph V) (s t : Finset V) : Prop :=
    s.card = 2 ∧ t.card = 2 ∧ Disjoint s t ∧
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b) ∧
    (∀ a ∈ s, ∀ b ∈ t, G.Adj a b)

abbrev Copy (G : SimpleGraph V) := {q : Finset V × Finset V // IsCopy G q.1 q.2}

noncomputable instance copyFintype (G : SimpleGraph V) : Fintype (Copy G) :=
  Fintype.ofFinite _

def LiteralFree (G : SimpleGraph V) : Prop := IsEmpty (Copy G)

def LiteralUnique (G : SimpleGraph V) : Prop :=
  LiteralFree G ∧ ∀ x y, x ≠ y → ¬ G.Adj x y →
    Fintype.card (Copy (insertEdge G x y)) = 1

omit [Fintype V] in
private theorem eq_pair_of_mem (s : Finset V) (h : s.card = 2)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : s = {a,b} := by
  apply (Finset.eq_of_subset_of_card_le (s := ({a,b} : Finset V)) (t := s) ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [h]
    exact (Finset.card_eq_two.mpr ⟨a,b,hne,rfl⟩).ge

omit [Fintype V] in
private theorem orient_pair (s : Finset V) (h : s.card = 2) {a : V} (ha : a ∈ s) :
    ∃ b, a ≠ b ∧ s = {a,b} := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨y,hxy,rfl⟩
  · exact ⟨x,hxy.symm, Finset.pair_comm _ _⟩

omit [Fintype V] in
private theorem pair_inj (a : V) {b c : V} (hb : a ≠ b) (_hc : a ≠ c) :
    ({a,b} : Finset V) = {a,c} → b = c := by
  intro h
  have hh : b ∈ ({a,c} : Finset V) := h ▸ (by simp : b ∈ ({a,b} : Finset V))
  simpa [hb.symm] using hh

def four (G : SimpleGraph V) (a b c d : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : c ≠ d) : Copy G := by
  refine ⟨({a,b},{c,d}), ?_⟩
  refine ⟨Finset.card_eq_two.mpr ⟨a,b,G.ne_of_adj hab,rfl⟩,
    Finset.card_eq_two.mpr ⟨c,d,hcd,rfl⟩, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ht
    rcases hz with rfl | rfl <;> rcases ht with e | e
    · exact G.ne_of_adj hac e
    · exact G.ne_of_adj had e
    · exact G.ne_of_adj hbc e
    · exact G.ne_of_adj hbd e
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact G.adj_symm hab
    · exact (hxy rfl).elim
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

theorem literalFree_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    LiteralFree G ↔ ∀ x y, G.Adj x y → (commonNbrs G x y).card ≤ 1 := by
  classical
  constructor
  · intro h x y hxy
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hn
    obtain ⟨hxa,hya⟩ := (mem_commonNbrs' G).mp ha
    obtain ⟨hxb,hyb⟩ := (mem_commonNbrs' G).mp hb
    exact h.false (four G x y a b hxy hxa hxb hya hyb hn)
  · intro h
    refine ⟨?_⟩
    rintro ⟨⟨s,t⟩, hs,ht,_,hcent,hcross⟩
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hs
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp ht
    have hc := h x y (hcent x (by simp) y (by simp) hxy)
    rw [Finset.card_le_one] at hc
    exact hab (hc a ((mem_commonNbrs' G).mpr ⟨hcross x (by simp) a (by simp),
        hcross y (by simp) a (by simp)⟩)
      b ((mem_commonNbrs' G).mpr ⟨hcross x (by simp) b (by simp),
        hcross y (by simp) b (by simp)⟩))

end UniqueDiamond

namespace UniqueDiamond

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The extra center and tip of a copy whose first endpoint is a center.
    Both old triangles on a shared edge would contradict LiteralFree. -/
abbrev Wing (x y : V) :=
  {p : V × V // G.Adj x p.1 ∧ G.Adj y p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2}

abbrev Middle (x y : V) := ↥((commonNbrs G x y).powersetCard 2)

abbrev InsertCode (x y : V) := Middle G x y ⊕ (Wing G x y ⊕ Wing G y x)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem old_of_away {x y a b : V} (h : (insertEdge G x y).Adj a b)
    (ha : (a ≠ x ∧ a ≠ y) ∨ (b ≠ x ∧ b ≠ y)) : G.Adj a b := by
  rcases h with h | ⟨_,h|h⟩
  · exact h
  · rcases ha with ha | ha
    · exact (ha.1 h.1).elim
    · exact (ha.2 h.2).elim
  · rcases ha with ha | ha
    · exact (ha.2 h.1).elim
    · exact (ha.1 h.2).elim

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem wing_away {x y : V} (p : Wing G x y) :
    p.1.1 ≠ x ∧ p.1.1 ≠ y :=
  ⟨(G.ne_of_adj p.2.1).symm,(G.ne_of_adj p.2.2.1).symm⟩

private def copyMiddle {x y : V} (hxy : x ≠ y) (t : Middle G x y) :
    Copy (insertEdge G x y) := by
  refine ⟨({x,y},t.1), ?_⟩
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp t.2
  refine ⟨Finset.card_eq_two.mpr ⟨x,y,hxy,rfl⟩, hcard, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha ht
    have hc := (mem_commonNbrs' G).mp (hsub ht)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact G.irrefl hc.1
    · exact G.irrefl hc.2
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a <;> subst b
    · exact (hab rfl).elim
    · exact inserted_adj G hxy
    · exact (insertEdge G x y).adj_symm (inserted_adj G hxy)
    · exact (hab rfl).elim
  · intro a ha b hb
    have hc := (mem_commonNbrs' G).mp (hsub hb)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Or.inl hc.1
    · exact Or.inl hc.2

private def copyWingL {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (p : Wing G x y) : Copy (insertEdge G x y) :=
  four _ x p.1.1 y p.1.2 (Or.inl p.2.1) (inserted_adj G hxy) (Or.inl p.2.2.2.1)
    (Or.inl (G.adj_symm p.2.2.1)) (Or.inl p.2.2.2.2) (fun h => hn (h.symm ▸ p.2.2.2.1))

private def copyWingR {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (p : Wing G y x) : Copy (insertEdge G x y) :=
  four _ y p.1.1 x p.1.2 (Or.inl p.2.1)
    ((insertEdge G x y).adj_symm (inserted_adj G hxy)) (Or.inl p.2.2.2.1)
    (Or.inl (G.adj_symm p.2.2.1)) (Or.inl p.2.2.2.2) (fun h => hn (G.adj_symm (h.symm ▸ p.2.2.2.1)))

private def encode {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    InsertCode G x y → Copy (insertEdge G x y)
  | .inl t => copyMiddle G hxy t
  | .inr (.inl p) => copyWingL G hxy hn p
  | .inr (.inr p) => copyWingR G hxy hn p

private theorem layer_tags {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    ∀ q : InsertCode G x y,
    (x ∈ (encode G hxy hn q).1.1, y ∈ (encode G hxy hn q).1.1) =
      (match q with | .inl _ => (True,True)
                    | .inr (.inl _) => (True,False)
                    | .inr (.inr _) => (False,True)) := by
  rintro (t | (p | p))
  · change (x ∈ ({x,y} : Finset V), y ∈ ({x,y} : Finset V)) = (True,True)
    simp
  · have hy := (wing_away G p).2
    change (x ∈ ({x,p.1.1} : Finset V), y ∈ ({x,p.1.1} : Finset V)) = (True,False)
    simp [hxy.symm,hy.symm]
  · have hx := (wing_away G p).2
    change (x ∈ ({y,p.1.1} : Finset V), y ∈ ({y,p.1.1} : Finset V)) = (False,True)
    simp [hxy,hx.symm]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem wing_inj {x y : V} (hn : ¬G.Adj x y) {p q : Wing G x y}
    (h₁ : ({x,p.1.1} : Finset V) = {x,q.1.1})
    (h₂ : ({y,p.1.2} : Finset V) = {y,q.1.2}) : p = q := by
  have hide (b : Wing G x y) : y ≠ b.1.2 := fun h => hn (h.symm ▸ b.2.2.2.1)
  apply Subtype.ext
  exact Prod.ext (pair_inj x (G.ne_of_adj p.2.1) (G.ne_of_adj q.2.1) h₁)
    (pair_inj y (hide p) (hide q) h₂)

private theorem encode_inj {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    Function.Injective (encode G hxy hn) := by
  intro i j h
  have ht := congrArg (fun r : Copy (insertEdge G x y) => (x ∈ r.1.1,y ∈ r.1.1)) h
  rw [layer_tags G hxy hn i, layer_tags G hxy hn j] at ht
  have h₁ := congrArg (fun r : Copy (insertEdge G x y) => r.1.1) h
  have h₂ := congrArg (fun r : Copy (insertEdge G x y) => r.1.2) h
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp at ht
  · exact congrArg Sum.inl (Subtype.ext h₂)
  · exact congrArg (fun p => Sum.inr (Sum.inl p)) (wing_inj G hn h₁ h₂)
  · exact congrArg (fun p => Sum.inr (Sum.inr p))
      (wing_inj G (fun h => hn (G.adj_symm h)) h₁ h₂)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem wing_from_copy {x y : V} {s t : Finset V}
    (h : IsCopy (insertEdge G x y) s t) (hx : x ∈ s) (hy : y ∈ t) :
    ∃ p : Wing G x y, s = {x,p.1.1} ∧ t = {y,p.1.2} := by
  obtain ⟨w,hw,hs⟩ := orient_pair s h.1 hx
  obtain ⟨z,hz,ht⟩ := orient_pair t h.2.1 hy
  have hws : w ∈ s := by simp [hs]
  have hzt : z ∈ t := by simp [ht]
  have hwy : w ≠ y := by
    intro e
    exact Finset.disjoint_left.mp h.2.2.1 hws (e.symm ▸ hy)
  have hzx : z ≠ x := by
    intro e
    exact Finset.disjoint_left.mp h.2.2.1 hx (e ▸ hzt)
  have wa : w ≠ x ∧ w ≠ y := ⟨hw.symm,hwy⟩
  have za : z ≠ x ∧ z ≠ y := ⟨hzx,hz.symm⟩
  have h1 := old_of_away G (h.2.2.2.1 x hx w hws hw) (Or.inr wa)
  have h2 := old_of_away G (h.2.2.2.2 w hws y hy) (Or.inl wa)
  have h3 := old_of_away G (h.2.2.2.2 x hx z hzt) (Or.inr za)
  have h4 := old_of_away G (h.2.2.2.2 w hws z hzt) (Or.inl wa)
  exact ⟨⟨(w,z),h1,G.adj_symm h2,h3,h4⟩,hs,ht⟩

private theorem encode_surj (hf : LiteralFree G) {x y : V}
    (hxy : x ≠ y) (hn : ¬ G.Adj x y) : Function.Surjective (encode G hxy hn) := by
  rintro ⟨⟨s,t⟩, hc⟩
  have hs : s.card = 2 := hc.1
  have ht : t.card = 2 := hc.2.1
  have hd : Disjoint s t := hc.2.2.1
  have need : (x ∈ s ∧ y ∈ s) ∨ (x ∈ s ∧ y ∈ t) ∨ (y ∈ s ∧ x ∈ t) := by
    by_contra hand
    refine hf.false ⟨(s,t),hs,ht,hd,?_ ,?_⟩
    · intro a ha b hb hab
      rcases hc.2.2.2.1 a ha b hb hab with h | ⟨_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
      · exact h
      · exact (hand (Or.inl ⟨ha,hb⟩)).elim
      · exact (hand (Or.inl ⟨hb,ha⟩)).elim
    · intro a ha b hb
      rcases hc.2.2.2.2 a ha b hb with h | ⟨_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
      · exact h
      · exact (hand (Or.inr (Or.inl ⟨ha,hb⟩))).elim
      · exact (hand (Or.inr (Or.inr ⟨ha,hb⟩))).elim
  rcases need with h | (h | h)
  · have he := eq_pair_of_mem s hs h.1 h.2 hxy
    have incl : t ⊆ commonNbrs G x y := by
      intro w hw
      have wa : w ≠ x ∧ w ≠ y := by
        constructor
        · intro e; exact Finset.disjoint_left.mp hd h.1 (e ▸ hw)
        · intro e; exact Finset.disjoint_left.mp hd h.2 (e ▸ hw)
      exact (mem_commonNbrs' G).mpr
        ⟨old_of_away G (hc.2.2.2.2 x h.1 w hw) (Or.inr wa),
         old_of_away G (hc.2.2.2.2 y h.2 w hw) (Or.inr wa)⟩
    refine ⟨.inl ⟨t,Finset.mem_powersetCard.mpr ⟨incl,ht⟩⟩, Subtype.ext ?_⟩
    exact Prod.ext he.symm rfl
  · obtain ⟨p,hp,hq⟩ := wing_from_copy G hc h.1 h.2
    exact ⟨.inr (.inl p), Subtype.ext (Prod.ext hp.symm hq.symm)⟩
  · have h' : IsCopy (insertEdge G y x) s t := by rwa [insertEdge_swap G y x]
    obtain ⟨p,hp,hq⟩ := wing_from_copy G h' h.1 h.2
    exact ⟨.inr (.inr p), Subtype.ext (Prod.ext hp.symm hq.symm)⟩

/-- Literal copies are intrinsically in bijection with exactly the three
    displayed categories. This statement does not quotient embeddings by fiat. -/
@[no_expose] noncomputable def countEquiv (hf : LiteralFree G) {x y : V}
    (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    InsertCode G x y ≃ Copy (insertEdge G x y) :=
  Equiv.ofBijective (encode G hxy hn) ⟨encode_inj G hxy hn, encode_surj G hf hxy hn⟩

end UniqueDiamond

namespace UniqueDiamond

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable instance wingFintype (x y : V) : Fintype (Wing G x y) :=
  Fintype.ofFinite _

noncomputable def triNbrs (x y : V) : Finset V := by
  classical
  exact (commonNbrs G x y).filter (TriangleEdge G x)

omit [DecidableEq V] in
theorem mem_triNbrs {x y w : V} :
    w ∈ triNbrs G x y ↔ w ∈ commonNbrs G x y ∧ TriangleEdge G x w := by
  classical
  simp [triNbrs]

omit [DecidableEq V] in
theorem commonNbrs_swap' (x y : V) : commonNbrs G x y = commonNbrs G y x := by
  classical
  ext w
  simp [commonNbrs,and_comm]

private noncomputable def wingEquiv (hf : LiteralFree G) (x y : V) :
    Wing G x y ≃ ↥(triNbrs G x y) := by
  classical
  let f : Wing G x y → ↥(triNbrs G x y) := fun p =>
    ⟨p.1.1, (mem_triNbrs G).mpr
      ⟨(mem_commonNbrs' G).mpr ⟨p.2.1,p.2.2.1⟩, p.2.1,p.1.2,p.2.2.2.1,p.2.2.2.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    have hh : p.1.1 = q.1.1 := congrArg Subtype.val eq
    have cap := (literalFree_iff G).mp hf x p.1.1 p.2.1
    have hp : p.1.2 ∈ commonNbrs G x p.1.1 :=
      (mem_commonNbrs' G).mpr ⟨p.2.2.2.1,p.2.2.2.2⟩
    have hq : q.1.2 ∈ commonNbrs G x p.1.1 := by
      rw [hh]
      exact (mem_commonNbrs' G).mpr ⟨q.2.2.2.1,q.2.2.2.2⟩
    exact Subtype.ext (Prod.ext hh (Finset.card_le_one.mp cap _ hp _ hq))
  · intro w
    obtain ⟨hC,hT⟩ := (mem_triNbrs G).mp w.2
    obtain ⟨hx,hy⟩ := (mem_commonNbrs' G).mp hC
    obtain ⟨z,hxz,hwz⟩ := hT.2
    exact ⟨⟨(w.1,z),hx,hy,hxz,hwz⟩,Subtype.ext rfl⟩

/-- Two unordered common neighbors, or an old triangular wing on either
    side. Copy count is computed as a cardinal, not an embedding count. -/
theorem count_formula (hf : LiteralFree G) {x y : V} (hxy : x ≠ y)
    (hn : ¬ G.Adj x y) :
    Fintype.card (Copy (insertEdge G x y)) =
      (commonNbrs G x y).card.choose 2 + (triNbrs G x y).card + (triNbrs G y x).card := by
  classical
  have hw (a b : V) :
      Fintype.card (Wing G a b) = (triNbrs G a b).card := by
    rw [Fintype.card_congr (wingEquiv G hf a b), Fintype.card_coe]
  calc
    _ = Fintype.card (InsertCode G x y) := (Fintype.card_congr (countEquiv G hf hxy hn)).symm
    _ = Fintype.card (Middle G x y) + (Fintype.card (Wing G x y) + Fintype.card (Wing G y x)) := by
      simp only [InsertCode,Fintype.card_sum]
    _ = _ := by
      rw [hw x y,hw y x,Fintype.card_coe,Finset.card_powersetCard,Nat.add_assoc]

omit [Fintype V] [DecidableEq V] in
/-- A general elementary counting equivalence for one or two common neighbors. -/
private theorem filters_one (C : Finset V) (P Q : V → Prop)
    [DecidablePred P] [DecidablePred Q] :
    C.card.choose 2 + (C.filter P).card + (C.filter Q).card = 1 ↔
      (C.card = 2 ∧ ∀ z ∈ C, ¬ P z ∧ ¬ Q z) ∨
      (C.card = 1 ∧ ∀ z ∈ C, (P z ∧ ¬ Q z) ∨ (¬ P z ∧ Q z)) := by
  constructor
  · intro h
    have high : C.card < 3 := by
      by_contra hn
      have hh := Nat.choose_le_choose 2 (show 3 ≤ C.card by omega)
      norm_num at hh
      omega
    have low : 0 < C.card := by
      by_contra hn
      have hc : C = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hc] at h
    by_cases hc : C.card = 2
    · left
      have h' : (C.filter P).card = 0 ∧ (C.filter Q).card = 0 := by
        rw [hc, Nat.choose_self] at h
        omega
      exact ⟨hc,fun z hz => ⟨(Finset.card_filter_eq_zero_iff.mp h'.1) z hz,
        (Finset.card_filter_eq_zero_iff.mp h'.2) z hz⟩⟩
    · right
      have hs : C.card = 1 := by omega
      obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hs
      refine ⟨hs, ?_⟩
      intro w hw
      have e : w = z := by simpa [hz] using hw
      subst w
      by_cases hp : P z <;> by_cases hq : Q z <;>
        norm_num [hz,Finset.filter_singleton,hp,hq] at h <;> simp [hp,hq]
  · rintro (⟨hc,h⟩|⟨hc,h⟩)
    · rw [hc,Nat.choose_self,
        Finset.card_filter_eq_zero_iff.mpr (fun z hz => (h z hz).1),
        Finset.card_filter_eq_zero_iff.mpr (fun z hz => (h z hz).2)]
    · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
      have hzC : z ∈ C := by simp [hz]
      rcases h z hzC with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;> norm_num [hz,Finset.filter_singleton,hp,hq]

/-- The paper's literal (non-induced) version and the common-neighbor
    interface of the classification are equivalent. Nontriviality is order ≥4
    and belongs on the classification theorem, not this equivalence. -/
theorem literalUnique_iff_local : LiteralUnique G ↔ Local G := by
  classical
  constructor
  · rintro ⟨hf,hu⟩
    refine ⟨(literalFree_iff G).mp hf,?_⟩
    intro x y he hn
    obtain h := hu x y he hn
    rw [count_formula G hf he hn] at h
    change (commonNbrs G x y).card.choose 2 +
      ((commonNbrs G x y).filter (TriangleEdge G x)).card +
      ((commonNbrs G y x).filter (TriangleEdge G y)).card = 1 at h
    rw [commonNbrs_swap' G y x] at h
    exact (filters_one _ _ _).mp h
  · rintro ⟨hc,hu⟩
    have hf := (literalFree_iff G).mpr hc
    refine ⟨hf,?_⟩
    intro x y he hn
    rw [count_formula G hf he hn]
    change (commonNbrs G x y).card.choose 2 +
      ((commonNbrs G x y).filter (TriangleEdge G x)).card +
      ((commonNbrs G y x).filter (TriangleEdge G y)).card = 1
    rw [commonNbrs_swap' G y x]
    exact (filters_one _ _ _).mpr (hu x y he hn)

end UniqueDiamond




namespace UniqueDiamond

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

/-- The actual selected edge set of a key, as an ambient simple graph.
    Vertices outside the four selected ones are isolated in this graph. -/
def chosen (D : Copy G) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((a ∈ D.1.1 ∧ b ∈ D.1.1) ∨ (a ∈ D.1.1 ∧ b ∈ D.1.2) ∨
      (a ∈ D.1.2 ∧ b ∈ D.1.1))
  symm := ⟨by
    intro a b h
    have hab := h.1.symm
    tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance chosenDecidable (D : Copy G) : DecidableRel (chosen D).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

omit [Fintype V] in
theorem chosen_le (D : Copy G) : chosen D ≤ G := by
  intro a b h
  rcases h with ⟨hne, ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩⟩
  · exact D.2.2.2.2.1 a ha b hb hne
  · exact D.2.2.2.2.2 a ha b hb
  · exact G.adj_symm (D.2.2.2.2.2 b hb a ha)

private theorem chosen_degree_center (D : Copy G) {a : V} (ha : a ∈ D.1.1) :
    (chosen D).degree a = 3 := by
  classical
  have hd := D.2.2.2.1
  have hat : a ∉ D.1.2 := fun h => Finset.disjoint_left.mp hd ha h
  have hn : (chosen D).neighborFinset a = (D.1.1.erase a) ∪ D.1.2 := by
    ext b
    rw [SimpleGraph.mem_neighborFinset]
    change (a ≠ b ∧
      ((a ∈ D.1.1 ∧ b ∈ D.1.1) ∨ (a ∈ D.1.1 ∧ b ∈ D.1.2) ∨
        (a ∈ D.1.2 ∧ b ∈ D.1.1))) ↔ _
    simp only [Finset.mem_union,Finset.mem_erase,ha,hat,true_and,false_and,or_false]
    constructor
    · rintro ⟨h,hh|hh⟩
      · exact Or.inl ⟨h.symm,hh⟩
      · exact Or.inr hh
    · rintro (⟨h,hh⟩|hh)
      · exact ⟨h.symm,Or.inl hh⟩
      · refine ⟨?_,Or.inr hh⟩
        intro e
        exact hat (e.symm ▸ hh)
  have he : Disjoint (D.1.1.erase a) D.1.2 :=
    hd.mono_left (Finset.erase_subset _ _)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn, Finset.card_union_of_disjoint he,
    Finset.card_erase_of_mem ha, D.2.1, D.2.2.1]

private theorem chosen_degree_tip (D : Copy G) {a : V} (ha : a ∈ D.1.2) :
    (chosen D).degree a = 2 := by
  classical
  have hac : a ∉ D.1.1 := fun h => Finset.disjoint_left.mp D.2.2.2.1 h ha
  have hn : (chosen D).neighborFinset a = D.1.1 := by
    ext b
    rw [SimpleGraph.mem_neighborFinset]
    change (a ≠ b ∧
      ((a ∈ D.1.1 ∧ b ∈ D.1.1) ∨ (a ∈ D.1.1 ∧ b ∈ D.1.2) ∨
        (a ∈ D.1.2 ∧ b ∈ D.1.1))) ↔ _
    simp only [ha,hac,true_and,false_and,false_or]
    exact ⟨And.right,fun h => ⟨fun e => hac (e.symm ▸ h),h⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hn,D.2.1]

private theorem chosen_degree_other (D : Copy G) {a : V}
    (hc : a ∉ D.1.1) (ht : a ∉ D.1.2) : (chosen D).degree a = 0 := by
  classical
  have hn : (chosen D).neighborFinset a = ∅ := by
    ext b
    rw [SimpleGraph.mem_neighborFinset]
    change (a ≠ b ∧
      ((a ∈ D.1.1 ∧ b ∈ D.1.1) ∨ (a ∈ D.1.1 ∧ b ∈ D.1.2) ∨
        (a ∈ D.1.2 ∧ b ∈ D.1.1))) ↔ _
    simp [hc,ht]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hn,Finset.card_empty]

private theorem chosen_degree_centers (D : Copy G) (a : V) :
    (chosen D).degree a = 3 ↔ a ∈ D.1.1 := by
  by_cases hc : a ∈ D.1.1
  · simp [hc,chosen_degree_center D hc]
  · by_cases ht : a ∈ D.1.2
    · simp [hc,chosen_degree_tip D ht]
    · simp [hc,chosen_degree_other D hc ht]

private theorem chosen_degree_tips (D : Copy G) (a : V) :
    (chosen D).degree a = 2 ↔ a ∈ D.1.2 := by
  by_cases ht : a ∈ D.1.2
  · simp [ht,chosen_degree_tip D ht]
  · by_cases hc : a ∈ D.1.1
    · simp [ht,chosen_degree_center D hc]
    · simp [ht,chosen_degree_other D hc ht]

private noncomputable def edgeDegree (H : SimpleGraph V) (a : V) : ℕ := by
  classical
  exact (Finset.univ.filter (H.Adj a)).card

omit [DecidableEq V] in
private theorem degree_eq_edgeDegree (H : SimpleGraph V) [DecidableRel H.Adj] (a : V) :
    H.degree a = edgeDegree H a := by
  classical
  unfold edgeDegree
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- Two distinct keys cannot represent the same literal edge set. -/
theorem chosen_injective : Function.Injective (chosen (G := G)) := by
  intro D E h
  apply Subtype.ext
  apply Prod.ext
  · ext a
    have deg : (chosen D).degree a = (chosen E).degree a := by
      rw [degree_eq_edgeDegree,degree_eq_edgeDegree,h]
    rw [← chosen_degree_centers D a, ← chosen_degree_centers E a, deg]
  · ext a
    have deg : (chosen D).degree a = (chosen E).degree a := by
      rw [degree_eq_edgeDegree,degree_eq_edgeDegree,h]
    rw [← chosen_degree_tips D a, ← chosen_degree_tips E a, deg]

/-- Relation naming exactly five edges, not any other host edge. -/
def DiamondEdges (a b p q x y : V) : Prop :=
  NewEdge a b x y ∨ NewEdge a p x y ∨ NewEdge a q x y ∨
  NewEdge b p x y ∨ NewEdge b q x y

/-- Literal copies without reference to the key representation:
    a subgraph is specified by its ambient edge set; the six inequalities
    witness four distinct vertices, and the adjacency is exactly five edges. -/
def FiveEdgeShape (H : SimpleGraph V) : Prop :=
  ∃ a b p q, a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ p ≠ q ∧
    ∀ x y, H.Adj x y ↔ DiamondEdges a b p q x y

abbrev ActualCopy (G : SimpleGraph V) := {H : SimpleGraph V // H ≤ G ∧ FiveEdgeShape H}

noncomputable instance actualCopyFintype (G : SimpleGraph V) : Fintype (ActualCopy G) :=
  Fintype.ofFinite _

omit [Fintype V] in
private theorem chosen_four_iff (D : Copy G) {a b p q : V}
    (hs : D.1.1 = {a,b}) (ht : D.1.2 = {p,q}) (x y : V) :
    (chosen D).Adj x y ↔ DiamondEdges a b p q x y := by
  change (x ≠ y ∧
    ((x ∈ D.1.1 ∧ y ∈ D.1.1) ∨ (x ∈ D.1.1 ∧ y ∈ D.1.2) ∨
      (x ∈ D.1.2 ∧ y ∈ D.1.1))) ↔ _
  rw [hs,ht]
  simp only [Finset.mem_insert,Finset.mem_singleton,DiamondEdges,NewEdge]
  constructor
  · rintro ⟨h,⟨(ex|ex),(ey|ey)⟩ | ⟨(ex|ex),(ey|ey)⟩ | ⟨(ex|ex),(ey|ey)⟩⟩
    all_goals first | exact (h (ex.trans ey.symm)).elim | tauto
  · tauto

omit [Fintype V] in
private theorem chosen_shape (D : Copy G) : FiveEdgeShape (chosen D) := by
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp D.2.1
  obtain ⟨p,q,hpq,ht⟩ := Finset.card_eq_two.mp D.2.2.1
  have hd := Finset.disjoint_left.mp D.2.2.2.1
  have neq {x y : V} (hx : x ∈ D.1.1) (hy : y ∈ D.1.2) : x ≠ y :=
    fun e => hd hx (e.symm ▸ hy)
  refine ⟨a,b,p,q,hab,neq ?_ ?_,neq ?_ ?_,neq ?_ ?_,neq ?_ ?_,hpq,chosen_four_iff D hs ht⟩
  all_goals simp [hs,ht]

omit [Fintype V] in
private theorem chosen_surj :
    Function.Surjective (fun D : Copy G => (⟨chosen D,chosen_le D,chosen_shape D⟩ : ActualCopy G)) := by
  rintro ⟨H,hHG,a,b,p,q,hab,hap,haq,hbp,hbq,hpq,hshape⟩
  have eab : G.Adj a b := hHG ((hshape a b).mpr (Or.inl ⟨hab,Or.inl ⟨rfl,rfl⟩⟩))
  have eap : G.Adj a p := hHG ((hshape a p).mpr (Or.inr (Or.inl ⟨hap,Or.inl ⟨rfl,rfl⟩⟩)))
  have eaq : G.Adj a q := hHG ((hshape a q).mpr (Or.inr (Or.inr (Or.inl ⟨haq,Or.inl ⟨rfl,rfl⟩⟩))))
  have ebp : G.Adj b p := hHG
    ((hshape b p).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbp,Or.inl ⟨rfl,rfl⟩⟩)))))
  have ebq : G.Adj b q := hHG
    ((hshape b q).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbq,Or.inl ⟨rfl,rfl⟩⟩)))))
  let D := four G a b p q eab eap eaq ebp ebq hpq
  refine ⟨D,Subtype.ext (SimpleGraph.ext ?_)⟩
  funext x y
  exact propext ((chosen_four_iff D rfl rfl x y).trans (hshape x y).symm)

/-- The counted objects are exactly literal edge-set subgraphs of diamond shape. -/
@[no_expose] noncomputable def copyEquivActual : Copy G ≃ ActualCopy G :=
  Equiv.ofBijective
    (fun D : Copy G => (⟨chosen D,chosen_le D,chosen_shape D⟩ : ActualCopy G))
    ⟨fun _ _ h => chosen_injective (congrArg Subtype.val h), chosen_surj⟩

theorem literalCopyCard (G : SimpleGraph V) :
    Fintype.card (Copy G) = Fintype.card (ActualCopy G) :=
  Fintype.card_congr copyEquivActual


/-- The order-independent content of the exact-saturation predicate using
    actual edge subsets, not the key representation. -/
def ActualUnique (G : SimpleGraph V) : Prop :=
  IsEmpty (ActualCopy G) ∧ ∀ x y, x ≠ y → ¬ G.Adj x y →
    Fintype.card (ActualCopy (insertEdge G x y)) = 1

theorem actualUnique_iff_literal (G : SimpleGraph V) : ActualUnique G ↔ LiteralUnique G := by
  constructor
  · rintro ⟨hf,hu⟩
    refine ⟨⟨fun D => hf.false (copyEquivActual D)⟩,?_⟩
    intro x y he hn
    rw [literalCopyCard]
    exact hu x y he hn
  · rintro ⟨hf,hu⟩
    refine ⟨⟨fun D => hf.false (copyEquivActual.symm D)⟩,?_⟩
    intro x y he hn
    rw [← literalCopyCard]
    exact hu x y he hn

theorem actualUnique_iff_local (G : SimpleGraph V) [DecidableRel G.Adj] :
    ActualUnique G ↔ Local G :=
  (actualUnique_iff_literal G).trans (literalUnique_iff_local G)

theorem actual_count_formula (G : SimpleGraph V) [DecidableRel G.Adj] (hf : IsEmpty (ActualCopy G))
    {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    Fintype.card (ActualCopy (insertEdge G x y)) =
      (commonNbrs G x y).card.choose 2 + (triNbrs G x y).card + (triNbrs G y x).card := by
  rw [← literalCopyCard]
  exact count_formula G ⟨fun D => hf.false (copyEquivActual D)⟩ hxy hn

end UniqueDiamond
