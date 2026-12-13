module

public import problems.zarankiewicz_rl_14x4.lean.reduction

/-! # Two obstructions involving double-dot rows -/

@[expose] public section

namespace ZarankiewiczRL

variable {m : ℕ} {d : Board m}

private theorem pairFirstNotDot {x y : Cell m} (p : Pair d x y)
    (h : d x = 1) : False := by
  have z := p.1
  omega

private theorem eqRowOfPairing {r : Fin m} {a b : Fin 4} {x y : Cell m}
    (hs : Simple d)
    (p : Pair d (r,a) (r,b))
    (dots : ∀ j, j ≠ a → j ≠ b → d (r,j) = 1)
    (q : Pair d x y)
    (hy : y.1 = r) :
    x.1 = r ∧ ((x.2 = a ∧ y.2 = b) ∨ (x.2 = b ∧ y.2 = a)) := by
  have H (j) (h : y.2 = j) : y = (r,j) := Prod.ext hy h
  by_cases ha : y.2 = a
  · have eq : y = (r,a) := H _ ha
    have q' : Pair d (r,a) x := eq ▸ q.symm
    have hx : x = (r,b) := hs.unique q' p
    exact ⟨congrArg Prod.fst hx, .inr ⟨congrArg Prod.snd hx,ha⟩⟩
  · by_cases hb : y.2 = b
    · have eq : y = (r,b) := H _ hb
      have q' : Pair d (r,b) x := eq ▸ q.symm
      have hx : x = (r,a) := hs.unique q' p.symm
      exact ⟨congrArg Prod.fst hx, .inl ⟨congrArg Prod.snd hx,hb⟩⟩
    · exact False.elim (pairFirstNotDot q.symm (by simpa [← hy] using dots y.2 ha hb))

/-- The selected vertical pair is incompatible with the four given dots. -/
theorem noVerticalAmongP
    (hs : Simple d) (hg : Grounded d)
    {r s t : Fin m} {a b : Fin 4}
    (ht₁ : t ≠ r) (ht₂ : t ≠ s) (hab : a ≠ b)
    (p : Pair d (r,a) (s,a))
    (rb : d (r,b) = 1) (sb : d (s,b) = 1)
    (ta : d (t,a) = 1) (tb : d (t,b) = 1) : False := by
  let R (i j : Fin m) : Prop :=
    (i = t ∧ (j = r ∨ j = s)) ∨ (j = t ∧ (i = r ∨ i = s))
  let C (i j : Fin 4) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
  let U (x y : Cell m) : Prop := R x.1 y.1 ∧ C x.2 y.2
  have symR {i j} : R i j → R j i := Or.symm
  have symC {i j} : C i j → C j i := fun h =>
    h.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)
  have columnNot {i j} : C i j → i ≠ j := by
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hab
    · exact hab.symm
  have rowNot {i j} : R i j → i ≠ j := by
    rintro (⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩)
    · exact ht₁
    · exact ht₂
    · exact ht₁.symm
    · exact ht₂.symm
  have nearCol {i j} : C i j → i = a ∨ i = b :=
    fun h => h.elim (fun k => .inl k.1) (fun k => .inr k.1)
  have dotT {x : Cell m} (h : x.1 = t) (h' : x.2 = a ∨ x.2 = b) : d x = 1 := by
    rcases h' with hh | hh
    · simpa only [← (show x = (t,a) from Prod.ext h hh)] using ta
    · simpa only [← (show x = (t,b) from Prod.ext h hh)] using tb
  have occ {x y : Cell m} (ht : U x y) : d x ≠ 0 := by
    have hc := nearCol ht.2
    rcases ht.1 with h | h
    · rw [dotT h.1 hc]; decide
    · rcases h.2 with hr | hr <;> rcases hc with hcol | hcol
      · rw [show x = (r,a) from Prod.ext hr hcol]; exact p.left
      · rw [show x = (r,b) from Prod.ext hr hcol,rb]; decide
      · rw [show x = (s,a) from Prod.ext hr hcol]; exact p.right
      · rw [show x = (s,b) from Prod.ext hr hcol,sb]; decide
  have hTrap : Trap d U := by
    constructor
    · exact fun h e => e.elim (rowNot h.1) (columnNot h.2)
    · exact occ
    · exact fun h => ⟨symR h.1,symC h.2⟩
    · exact fun h => ⟨h.1,symC h.2⟩
    · intro x y h xy _
      rcases h.1 with h₁ | h₂
      · exact pairFirstNotDot xy (dotT h₁.1 (nearCol h.2))
      · exact pairFirstNotDot xy.symm (dotT h₂.1 (nearCol (symC h.2)))
    · intro x y z h xy
      right
      rcases h.1 with h₁ | h₂
      · exact False.elim (pairFirstNotDot xy.symm (dotT h₁.1 (nearCol h.2)))
      · rcases h₂.2 with hy | hy <;> rcases nearCol h.2 with hyc | hyc
        · have Q : Pair d (r,a) x := (show y = (r,a) from Prod.ext hy hyc) ▸ xy.symm
          have hx := hs.unique Q p
          exact ⟨.inr ⟨h₂.1,.inr (congrArg Prod.fst hx)⟩,
            by simpa only [congrArg Prod.snd hx,hyc] using h.2⟩
        · exact False.elim (pairFirstNotDot xy.symm (by rw [show y = (r,b) from Prod.ext hy hyc]; exact rb))
        · have Q : Pair d (s,a) x := (show y = (s,a) from Prod.ext hy hyc) ▸ xy.symm
          have hx := hs.unique Q p.symm
          exact ⟨.inr ⟨h₂.1,.inl (congrArg Prod.fst hx)⟩,
            by simpa only [congrArg Prod.snd hx,hyc] using h.2⟩
        · exact False.elim (pairFirstNotDot xy.symm (by rw [show y = (s,b) from Prod.ext hy hyc]; exact sb))
  have inU : U (r,a) (t,b) := ⟨.inr ⟨rfl,.inl rfl⟩,.inl ⟨rfl,rfl⟩⟩
  exact hTrap.not_ground inU (hg _ _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Two edges, with loops allowed, do not connect the four columns. -/
private theorem twoEdgesCut :
    ∀ a b c d : Fin 4, ∃ bits : Fin 16,
      bits.val.testBit a.val = bits.val.testBit b.val ∧
      bits.val.testBit c.val = bits.val.testBit d.val ∧
      ∃ i j : Fin 4, bits.val.testBit i.val ≠ bits.val.testBit j.val := by
  decide +kernel

/-- Two full rows, each having just one horizontal pair and two dots,
give a nontrivial inter-row trap. -/
theorem noTwoHorizontalP (hs : Simple d) (hf : Full d) (hg : Grounded d)
    {r s : Fin m} {a b c e : Fin 4} (hrs : r ≠ s)
    (p : Pair d (r,a) (r,b)) (q : Pair d (s,c) (s,e))
    (hd₁ : ∀ j, j ≠ a → j ≠ b → d (r,j) = 1)
    (hd₂ : ∀ j, j ≠ c → j ≠ e → d (s,j) = 1) : False := by
  obtain ⟨bits,hab,hce,i,j,hij⟩ := twoEdgesCut a b c e
  let f (z : Fin 4) : Bool := bits.val.testBit z.val
  let R (i j : Fin m) : Prop := (i = r ∧ j = s) ∨ (i = s ∧ j = r)
  let U (x y : Cell m) : Prop := R x.1 y.1 ∧ f x.2 ≠ f y.2
  have swapR {i j} : R i j → R j i := fun h =>
    h.elim (fun k => .inr ⟨k.2,k.1⟩) (fun k => .inl ⟨k.2,k.1⟩)
  have neR {i j} : R i j → i ≠ j := by
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hrs
    · exact hrs.symm
  have stable {x y : Cell m} (p' : Pair d x y) (hy : y.1 = r ∨ y.1 = s) :
      x.1 = y.1 ∧ f x.2 = f y.2 := by
    rcases hy with hy | hy
    · obtain ⟨hr, h⟩ := eqRowOfPairing hs p hd₁ p' hy
      refine ⟨hr.trans hy.symm,?_⟩
      rcases h with ⟨hx,hyc⟩ | ⟨hx,hyc⟩
      · simpa only [hx,hyc] using hab
      · simpa only [hx,hyc] using hab.symm
    · obtain ⟨hr, h⟩ := eqRowOfPairing hs q hd₂ p' hy
      refine ⟨hr.trans hy.symm,?_⟩
      rcases h with ⟨hx,hyc⟩ | ⟨hx,hyc⟩
      · simpa only [hx,hyc] using hce
      · simpa only [hx,hyc] using hce.symm
  have inRows {x y : Cell m} (h : U x y) : x.1 = r ∨ x.1 = s :=
    h.1.elim (fun k => .inl k.1) (fun k => .inr k.1)
  have trap : Trap d U := by
    constructor
    · exact fun h e => e.elim (neR h.1) (fun eq => h.2 (congrArg f eq))
    · exact fun _ => hf _
    · exact fun h => ⟨swapR h.1,h.2.symm⟩
    · exact fun h => ⟨h.1,h.2.symm⟩
    · exact fun h xy _ => neR h.1 (stable xy.symm (inRows h)).1.symm
    · intro x y z h xy
      obtain ⟨hr,hc⟩ := stable xy (inRows h)
      exact .inr ⟨hr.symm ▸ h.1,fun e => h.2 (hc.symm.trans e)⟩
  have inU : U (r,i) (s,j) := ⟨.inl ⟨rfl,rfl⟩,hij⟩
  exact trap.not_ground inU (hg _ _)

open Finset

/-- In a packed admissible board there is no vertical pair between two P rows. -/
theorem Packed.noVerticalP (h : Packed d) (hg : Grounded d)
    {r s : Fin m} {a : Fin 4} (hr : r ∈ P d) (hs : s ∈ P d)
    (pa : Pair d (r,a) (s,a)) : False := by
  let A := univ.filter (fun j : Fin 4 => d (r,j) = 1)
  let B := univ.filter (fun j : Fin 4 => d (s,j) = 1)
  have hcA : A.card = 2 := (mem_filter.mp hr).2
  have hcB : B.card = 2 := (mem_filter.mp hs).2
  have hna : d (r,a) ≠ 1 := pairFirstNotDot pa
  have hnb : d (s,a) ≠ 1 := pairFirstNotDot pa.symm
  have sub : A ∪ B ⊆ (univ.erase a) := by
    intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    subst x
    rcases mem_union.mp hx with z | z
    · exact hna (mem_filter.mp z).2
    · exact hnb (mem_filter.mp z).2
  have le : (A ∪ B).card ≤ 3 := by
    have := card_le_card sub
    simpa [card_erase_of_mem (mem_univ a)] using this
  have hb : ∃ b, b ∈ A ∧ b ∈ B := by
    by_contra ht
    have disj : Disjoint A B := disjoint_left.mpr fun b ha hb => ht ⟨b,ha,hb⟩
    rw [card_union_of_disjoint disj,hcA,hcB] at le
    omega
  obtain ⟨b,ha,hb⟩ := hb
  have rb := (mem_filter.mp ha).2
  have sb := (mem_filter.mp hb).2
  have hab : a ≠ b := fun he => hna (he ▸ rb)
  have ex : ∃ t, d (t,a) = 1 ∧ d (t,b) = 1 := by
    rcases lt_or_gt_of_ne hab with ab | ba
    · exact ((skeleton h.free h.dots).2 a b ab).exists
    · obtain ⟨t,ta,tb⟩ := ((skeleton h.free h.dots).2 b a ba).exists
      exact ⟨t,tb,ta⟩
  obtain ⟨t,ta,tb⟩ := ex
  have ht₁ : t ≠ r := fun eq => hna (eq ▸ ta)
  have ht₂ : t ≠ s := fun eq => hnb (eq ▸ ta)
  exact noVerticalAmongP h.simple hg ht₁ ht₂ hab pa rb sb ta tb

private theorem dotsOutsideTwo {r : Fin m} {a b : Fin 4} (hr : r ∈ P d)
    (hab : a ≠ b) (ha : d (r,a) ≠ 1) (hb : d (r,b) ≠ 1) :
    ∀ j, j ≠ a → j ≠ b → d (r,j) = 1 := by
  let A := univ.filter (fun j : Fin 4 => d (r,j) = 1)
  let B := (univ.erase a).erase b
  have cA : A.card = 2 := (mem_filter.mp hr).2
  have cB : B.card = 2 := by
    have mb : b ∈ (univ : Finset (Fin 4)).erase a := by simp [hab.symm]
    change (((univ : Finset (Fin 4)).erase a).erase b).card = 2
    rw [card_erase_of_mem mb,card_erase_of_mem (mem_univ a)]
    decide
  have S : A ⊆ B := by
    intro j hdot
    have d1 := (mem_filter.mp hdot).2
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    · intro he
      subst j
      exact hb d1
    · intro he
      subst j
      exact ha d1
  have eq : A = B := eq_of_subset_of_card_le S (by rw [cA,cB])
  intro j hj₁ hj₂
  have mem : j ∈ B := by simp [B,hj₁,hj₂]
  rw [← eq] at mem
  exact (mem_filter.mp mem).2

private theorem dotsOutsideHorizontal {r : Fin m} {a b : Fin 4} (hr : r ∈ P d)
    (p : Pair d (r,a) (r,b)) : ∀ j, j ≠ a → j ≠ b → d (r,j) = 1 :=
  dotsOutsideTwo hr (fun e => p.2.2 (Prod.ext rfl e))
    (pairFirstNotDot p) (pairFirstNotDot p.symm)

theorem Packed.horizontalPairIsolatesRow (h : Packed d)
    {r : Fin m} {a b : Fin 4} (hr : r ∈ P d) (p : Pair d (r,a) (r,b))
    {x y : Cell m} (q : Pair d x y) (hy : y.1 = r) : x.1 = r :=
  (eqRowOfPairing h.simple p (dotsOutsideHorizontal hr p) q hy).1

private theorem complementaryColumns :
    ∀ a b : Fin 4, a ≠ b → ∃ c e : Fin 4, c ≠ e ∧ c ≠ a ∧ c ≠ b ∧ e ≠ a ∧ e ≠ b := by
  decide +kernel

/-- Two P rows cannot host a complementary block. Its two columns would be
the nondot columns of both rows, leaving a four-dot rectangle. -/
theorem Packed.noComplementaryP (h : Packed d)
    {r s : Fin m} {a b : Fin 4} (hrs : r ≠ s) (hab : a ≠ b)
    (hr : r ∈ P d) (hs : s ∈ P d)
    (p : Pair d (r,a) (s,b)) (q : Pair d (r,b) (s,a)) : False := by
  have hr' := dotsOutsideTwo hr hab (pairFirstNotDot p) (pairFirstNotDot q)
  have hs' := dotsOutsideTwo hs hab (pairFirstNotDot q.symm) (pairFirstNotDot p.symm)
  obtain ⟨c,e,hce,hca,hcb,hea,heb⟩ := complementaryColumns a b hab
  exact h.free r s c e hrs hce (hr' c hca hcb) (hr' e hea heb)
    (hs' c hca hcb) (hs' e hea heb)

/-- Two distinct P rows of a packed admissible board cannot both have a loop. -/
theorem Packed.noTwoHorizontalP (h : Packed d) (hg : Grounded d)
    {r s : Fin m} {a b c e : Fin 4} (hrs : r ≠ s)
    (hr : r ∈ P d) (hs : s ∈ P d)
    (pa : Pair d (r,a) (r,b)) (pb : Pair d (s,c) (s,e)) : False :=
  ZarankiewiczRL.noTwoHorizontalP h.simple h.full hg hrs pa pb
    (dotsOutsideHorizontal hr pa) (dotsOutsideHorizontal hs pb)

#print axioms Packed.noVerticalP
#print axioms Packed.horizontalPairIsolatesRow
#print axioms Packed.noComplementaryP
#print axioms Packed.noTwoHorizontalP

end ZarankiewiczRL
