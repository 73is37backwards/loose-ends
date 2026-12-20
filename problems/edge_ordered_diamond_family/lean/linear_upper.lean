module

public import problems.edge_ordered_diamond_family.lean.linear_lower

@[expose] public section

namespace OrderedDiamondFamily
open scoped Sym2
open EdgeOrderedDiamond (Graph Valid insertEdge edgeFinset)
open Finset

abbrev LinearVertex (t : ℕ) := Bool ⊕ Fin t

abbrev linHub {t : ℕ} (a : Bool) : LinearVertex t := Sum.inl a
abbrev linLeaf {t : ℕ} (i : Fin t) : LinearVertex t := Sum.inr i

private def linearEdgePair (t : ℕ) : Option (Bool × Fin t) → Sym2 (LinearVertex t)
  | none => s(linHub false, linHub true)
  | some (a,i) => s(linHub a, linLeaf i)

private theorem linearEdgePair_injective (t : ℕ) : Function.Injective (linearEdgePair t) := by
  intro x y he
  cases x <;> cases y
  · rfl
  · rename_i p
    have hh := Sym2.eq_iff.1 he
    simp [linHub, linLeaf] at hh
  · rename_i p
    have hh := Sym2.eq_iff.1 he
    simp [linHub, linLeaf] at hh
  · rename_i p q
    obtain ⟨a,i⟩ := p
    obtain ⟨b,j⟩ := q
    have hh := Sym2.eq_iff.1 he
    simpa [linearEdgePair, linHub, linLeaf] using hh

private def spoke {t : ℕ} (p : FigurePattern) (a : Bool) (i : Fin t) : ℕ :=
  match p, a with
  | .d3, false => 2 * i.val + 1
  | .d3, true => 2 * i.val + 2
  | .d5, true => 2 * t - i.val
  | _, false => i.val + 1
  | _, true => t + i.val + 1

private def linearNat (p : FigurePattern) (t : ℕ) : Option (Bool × Fin t) → ℕ
  | none => 2 * t + 1
  | some (a,i) => spoke p a i

private theorem spoke_lt_bridge {p : FigurePattern} {t : ℕ}
    (a : Bool) (i : Fin t) : spoke p a i < 2*t+1 := by
  have hi := i.isLt
  cases p <;> cases a <;> simp only [spoke] <;> omega

private theorem linearNat_injective {p : FigurePattern} (t : ℕ) :
    Function.Injective (linearNat p t) := by
  intro x y he
  cases x <;> cases y
  · rfl
  · rename_i yi
    obtain ⟨a,i⟩ := yi
    have hi := spoke_lt_bridge (p:=p) a i
    simp only [linearNat] at he
    omega
  · rename_i xi
    obtain ⟨a,i⟩ := xi
    have hi := spoke_lt_bridge (p:=p) a i
    simp only [linearNat] at he
    omega
  · rename_i xi yi
    obtain ⟨a,i⟩ := xi
    obtain ⟨b,j⟩ := yi
    have hi := i.isLt
    have hj := j.isLt
    have hbij : a = b ∧ i.val = j.val := by
      cases p <;> cases a <;> cases b <;> simp only [linearNat,spoke] at he <;>
      constructor <;> first | rfl | omega
    exact congrArg some (Prod.ext hbij.1 (Fin.ext hbij.2))

private noncomputable def linearEmbedding (t : ℕ) :
    Option (Bool × Fin t) ↪ Sym2 (LinearVertex t) :=
  ⟨linearEdgePair t, linearEdgePair_injective t⟩

/-- Two hubs joined by the largest edge, with the three labelings of Claim 26. -/
private noncomputable def linearGraph (p : FigurePattern) (t : ℕ) : Graph (LinearVertex t) := by
  classical
  exact fun e =>
    if h : ∃ f, linearEdgePair t f = e then some (linearNat p t (Classical.choose h) : ℚ)
    else none

private theorem linearGraph_enc {p : FigurePattern} {t : ℕ} (f : Option (Bool × Fin t)) :
    linearGraph p t (linearEdgePair t f) = some (linearNat p t f : ℚ) := by
  classical
  have h : ∃ g, linearEdgePair t g = linearEdgePair t f := ⟨f,rfl⟩
  have hh : Classical.choose h = f := linearEdgePair_injective t (Classical.choose_spec h)
  simp [linearGraph, h, hh]

private theorem linearGraph_abs {p : FigurePattern} {t : ℕ} {e : Sym2 (LinearVertex t)}
    (h : ¬∃ f, linearEdgePair t f = e) : linearGraph p t e = none := by
  classical
  simp [linearGraph, h]

private theorem linearGraph_present {p : FigurePattern} {t : ℕ} {e : Sym2 (LinearVertex t)}
    (h : linearGraph p t e ≠ none) : ∃ f, linearEdgePair t f = e := by
  classical
  by_contra ht
  exact h (linearGraph_abs ht)

@[simp] private theorem linearGraph_hl {p : FigurePattern} {t : ℕ} (a : Bool) (i : Fin t) :
    linearGraph p t s(linHub a, linLeaf i) = some (spoke p a i : ℚ) :=
  linearGraph_enc (some (a,i))

@[simp] private theorem linearGraph_lh {p : FigurePattern} {t : ℕ} (i : Fin t) (a : Bool) :
    linearGraph p t s(linLeaf i, linHub a) = some (spoke p a i : ℚ) := by
  rw [Sym2.eq_swap, linearGraph_hl]

@[simp] private theorem linearGraph_ll {p : FigurePattern} {t : ℕ} (i j : Fin t) :
    linearGraph p t s(linLeaf i, linLeaf j) = none := by
  apply linearGraph_abs
  intro h; obtain ⟨f,hf⟩ := h
  cases f <;> simp [linearEdgePair] at hf

@[simp] private theorem linearGraph_hh {p : FigurePattern} {t : ℕ} (a b : Bool) :
    linearGraph p t s(linHub a, linHub b) = if a = b then none else some (2*t+1 : ℚ) := by
  cases a <;> cases b
  · simp only [ite_true]
    apply linearGraph_abs
    intro h; obtain ⟨f,hf⟩ := h
    cases f <;> simp [linearEdgePair] at hf
  · simpa [linearEdgePair, linearNat] using (linearGraph_enc (p:=p) (t:=t) none)
  · rw [Sym2.eq_swap]
    simpa [linearEdgePair, linearNat] using (linearGraph_enc (p:=p) (t:=t) none)
  · simp only [ite_true]
    apply linearGraph_abs
    intro h; obtain ⟨f,hf⟩ := h
    cases f <;> simp [linearEdgePair] at hf

private theorem linearGraph_valid (p : FigurePattern) (t : ℕ) : Valid (linearGraph p t) := by
  constructor
  · intro x
    cases x
    · exact by simp
    · exact linearGraph_ll _ _
  · intro e f z he hf
    obtain ⟨u,hu⟩ := linearGraph_present (p:=p) (e:=e) (by simp [he])
    obtain ⟨v,hv⟩ := linearGraph_present (p:=p) (e:=f) (by simp [hf])
    rw [← hu,linearGraph_enc] at he
    rw [← hv,linearGraph_enc] at hf
    have hcast : (linearNat p t u : ℚ) = (linearNat p t v : ℚ) :=
      (Option.some.inj he).trans (Option.some.inj hf).symm
    have heq : u = v := linearNat_injective t (by exact_mod_cast hcast)
    rw [← hu, ← hv, heq]

private theorem linearGraph_free (p : FigurePattern) (t : ℕ) : Free p (linearGraph p t) := by
  constructor
  rintro ⟨a,b,v,w,hab,hav,haw,hbv,hbw,hvw,r,s,t',u,q,eab,eav,eaw,ebw,ebv,hmin,hwings⟩
  cases a <;> cases b <;> cases v <;> cases w <;>
    simp_all
  all_goals
    repeat first | cases ‹Bool›
  all_goals simp_all
  all_goals
    have hh (a : Bool) (i : Fin t) : (spoke p a i : ℚ) < (2*t+1 : ℚ) := by
      exact_mod_cast spoke_lt_bridge (p:=p) a i
    rw [← eab, ← eav] at hmin
    exact (not_lt_of_ge (le_of_lt (hh _ _))) hmin

private theorem linearGraph_card (p : FigurePattern) (t : ℕ) :
    (edgeFinset (linearGraph p t)).card = 2 * (t + 2) - 3 := by
  classical
  have hset : edgeFinset (linearGraph p t) = univ.map (linearEmbedding t) := by
    ext e
    simp only [EdgeOrderedDiamond.mem_edgeFinset, mem_map, mem_univ, true_and]
    constructor
    · exact linearGraph_present
    · rintro ⟨f,rfl⟩
      change linearGraph p t (linearEdgePair t f) ≠ none
      simp [linearGraph_enc]
  rw [hset,card_map,card_univ]
  simp
  omega

private theorem linearWings {p : FigurePattern} (hp : p.nonreversed) {t : ℕ}
    (i j : Fin t) (hij : i < j) :
    Wings p (spoke p false i) (spoke p true i) (spoke p true j) (spoke p false j) := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : i.val < j.val := hij
  rcases hp with rfl | rfl | rfl <;> simp only [Wings] <;>
    refine ⟨?_,?_,?_⟩ <;> exact Nat.cast_lt.mpr (by simp only [spoke]; omega)

private theorem linearGraph_create {p : FigurePattern} (hp : p.nonreversed) {t : ℕ}
    (i j : Fin t) (hij : i < j) (z : ℚ) (hz : z < spoke p false i) :
    ∃ C : Copy p (insertEdge (linearGraph p t) s(linLeaf i,linLeaf j) z),
      C.uses s(linLeaf i,linLeaf j) := by
  have hnij := ne_of_lt hij
  refine ⟨{ a := linLeaf i, b := linLeaf j, v := linHub false, w := linHub true
            ab := by simp [linLeaf, hnij]
            av := by simp [linLeaf,linHub]
            aw := by simp [linLeaf,linHub]
            bv := by simp [linLeaf,linHub]
            bw := by simp [linLeaf,linHub]
            vw := by simp [linHub]
            labAB := z, labAV := spoke p false i, labAW := spoke p true i
            labBW := spoke p true j, labBV := spoke p false j
            hAB := by simp [insertEdge]
            hAV := by simp [insertEdge]
            hAW := by simp [insertEdge]
            hBW := by simp [insertEdge]
            hBV := by simp [insertEdge]
            smallest := hz
            wingOrder := linearWings hp i j hij }, Or.inl rfl⟩

private theorem linearGraph_min {p : FigurePattern} (hp : p.nonreversed) (t : ℕ) :
    MinSemi p (linearGraph p t) := by
  refine ⟨linearGraph_valid p t, ?_⟩
  intro x y hxy hnone z hz
  cases x <;> cases y
  · rename_i a b
    change linHub a ≠ linHub b at hxy
    change linearGraph p t s(linHub a,linHub b) = none at hnone
    have hab : a ≠ b := fun he => hxy (congrArg linHub he)
    simp [hab] at hnone
  · rename_i a i
    change linearGraph p t s(linHub a,linLeaf i) = none at hnone
    simp at hnone
  · rename_i i a
    change linearGraph p t s(linLeaf i,linHub a) = none at hnone
    simp at hnone
  · rename_i i j
    have hne : i ≠ j := fun he => hxy (congrArg linLeaf he)
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact linearGraph_create hp i j hl z (hz _ _ (linearGraph_hl false i))
    · have hswap : s(linLeaf j,linLeaf i) = s(linLeaf i,linLeaf j) := Sym2.eq_swap
      change ∃ C : Copy p (insertEdge (linearGraph p t) s(linLeaf i,linLeaf j) z),
        C.uses s(linLeaf i,linLeaf j)
      rw [← hswap]
      exact linearGraph_create hp j i hl z (hz _ _ (linearGraph_hl false j))

/-- The sharp lower bound and a matching free host give
exactly 2n−3 for both minimum-position functions when n=t+2. -/
theorem linear_min_exact {p : FigurePattern} (hp : p.nonreversed) (t : ℕ) :
    (∀ G : Graph (LinearVertex t), MinSemi p G → 2 * (t + 2) - 3 ≤ (edgeFinset G).card) ∧
    (∃ G : Graph (LinearVertex t), Free p G ∧ MinSemi p G ∧
      (edgeFinset G).card = 2 * (t + 2) - 3) := by
  constructor
  · intro G hG
    have hc : Fintype.card (LinearVertex t) = t + 2 := by simp [LinearVertex, Nat.add_comm]
    have hn : 2 ≤ Fintype.card (LinearVertex t) := by omega
    simpa only [hc] using linear_min_lower hp hG hn
  · exact ⟨linearGraph p t,linearGraph_free p t,linearGraph_min hp t,linearGraph_card p t⟩

end OrderedDiamondFamily


