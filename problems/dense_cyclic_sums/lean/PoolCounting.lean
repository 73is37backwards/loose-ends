module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

@[expose] public section

namespace DenseCyclicSums

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- The three candidate symbols are distinct. -/
def poolValid (S Y : Finset G) (x y : G) : Finset (G × G) :=
  (S ×ˢ Y).filter (fun ab => ab.1 ≠ x ∧ ab.2 ≠ y ∧ ab.1 + y ≠ x + ab.2)

/-- Candidate reserve edges whose two replacement symbols are in the pool. -/
def poolGood (P S Y : Finset G) (x y : G) : Finset (G × G) :=
  (poolValid S Y x y).filter (fun ab => ab.1 + y ∈ P ∧ x + ab.2 ∈ P ∧ ab.1 + ab.2 ∉ P)

omit [Fintype G] in
@[simp] theorem mem_poolValid {S Y : Finset G} {x y : G} {ab : G × G} :
    ab ∈ poolValid S Y x y ↔ ab.1 ∈ S ∧ ab.2 ∈ Y ∧
      ab.1 ≠ x ∧ ab.2 ≠ y ∧ ab.1 + y ≠ x + ab.2 := by
  simp [poolValid, and_assoc]

omit [Fintype G] in
@[simp] theorem mem_poolGood {P S Y : Finset G} {x y : G} {ab : G × G} :
    ab ∈ poolGood P S Y x y ↔ ab.1 ∈ S ∧ ab.2 ∈ Y ∧
      ab.1 ≠ x ∧ ab.2 ≠ y ∧ ab.1 + y ≠ x + ab.2 ∧
      ab.1 + y ∈ P ∧ x + ab.2 ∈ P ∧ ab.1 + ab.2 ∉ P := by
  simp [poolGood, and_assoc]

/-- Changing only a single coordinate of a subset of a finite universe. -/
def OneCoordinate (P Q : Finset G) (d : G) : Prop :=
  ∀ v : G, v ≠ d → (v ∈ P ↔ v ∈ Q)

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
theorem OneCoordinate.symm {P Q : Finset G} {d : G} (h : OneCoordinate P Q d) :
    OneCoordinate Q P d := fun v hv => (h v hv).symm

structure PoolWitness (p : ℝ) (P S Y : Finset G) : Prop where
  size : (P.card : ℝ) ≤ 2*p*(Fintype.card G : ℝ)
  good : ∀ x y, p^2*(Fintype.card G : ℝ)^2/16 ≤ ((poolGood P S Y x y).card : ℝ)

omit [DecidableEq G] [AddCommGroup G] in
private theorem card_le_univ_of_fst (T : Finset (G × G))
    (h : (↑T : Set (G × G)).InjOn Prod.fst) : T.card ≤ Fintype.card G := by
  simpa using (Finset.card_le_card_of_injOn Prod.fst (t := (Finset.univ : Finset G))
    (fun _ _ => Finset.mem_univ _) h)

omit [DecidableEq G] [AddCommGroup G] in
private theorem card_le_univ_of_snd (T : Finset (G × G))
    (h : (↑T : Set (G × G)).InjOn Prod.snd) : T.card ≤ Fintype.card G := by
  simpa using (Finset.card_le_card_of_injOn Prod.snd (t := (Finset.univ : Finset G))
    (fun _ _ => Finset.mem_univ _) h)

omit [AddCommGroup G] in
private theorem fixed_fst_card (T : Finset (G × G)) (x : G) :
    (T.filter (fun ab => ab.1 = x)).card ≤ Fintype.card G := by
  apply card_le_univ_of_snd
  intro a ha b hb heq
  have ha' := (Finset.mem_filter.mp (show a ∈ T.filter (fun ab => ab.1 = x) from ha)).2
  have hb' := (Finset.mem_filter.mp (show b ∈ T.filter (fun ab => ab.1 = x) from hb)).2
  exact Prod.ext (ha'.trans hb'.symm) heq

omit [AddCommGroup G] in
private theorem fixed_snd_card (T : Finset (G × G)) (y : G) :
    (T.filter (fun ab => ab.2 = y)).card ≤ Fintype.card G := by
  apply card_le_univ_of_fst
  intro a ha b hb heq
  have ha' := (Finset.mem_filter.mp (show a ∈ T.filter (fun ab => ab.2 = y) from ha)).2
  have hb' := (Finset.mem_filter.mp (show b ∈ T.filter (fun ab => ab.2 = y) from hb)).2
  exact Prod.ext heq (ha'.trans hb'.symm)

private theorem diagonal_card (T : Finset (G × G)) (x y : G) :
    (T.filter (fun ab => ab.1 + y = x + ab.2)).card ≤ Fintype.card G := by
  apply card_le_univ_of_fst
  intro a ha b hb heq
  have ha' := (Finset.mem_filter.mp (show a ∈ T.filter (fun ab => ab.1 + y = x + ab.2) from ha)).2
  have hb' := (Finset.mem_filter.mp (show b ∈ T.filter (fun ab => ab.1 + y = x + ab.2) from hb)).2
  have h : x + a.2 = x + b.2 := by rw [← ha', ← hb', heq]
  exact Prod.ext heq (add_left_cancel h)

private theorem sum_fiber_card (T : Finset (G × G)) (d : G) :
    (T.filter (fun ab => ab.1 + ab.2 = d)).card ≤ Fintype.card G := by
  apply card_le_univ_of_fst
  intro a ha b hb heq
  have ha' := (Finset.mem_filter.mp (show a ∈ T.filter (fun ab => ab.1 + ab.2 = d) from ha)).2
  have hb' := (Finset.mem_filter.mp (show b ∈ T.filter (fun ab => ab.1 + ab.2 = d) from hb)).2
  have h : a.1 + a.2 = a.1 + b.2 := by rw [ha', heq, hb']
  exact Prod.ext heq (add_left_cancel h)

/-- At most three fibers of size `|G|` are invalid. -/
theorem poolValid_card (S Y : Finset G) (x y : G) :
    S.card * Y.card ≤ (poolValid S Y x y).card + 3 * Fintype.card G := by
  let T := S ×ˢ Y
  let A := T.filter (fun ab => ab.1 = x)
  let B := T.filter (fun ab => ab.2 = y)
  let C := T.filter (fun ab => ab.1 + y = x + ab.2)
  have huv : T ⊆ poolValid S Y x y ∪ A ∪ B ∪ C := by
    intro ab hab
    by_cases ha : ab.1 = x
    · simp [A, ha, hab]
    by_cases hb : ab.2 = y
    · simp [B, hb, hab]
    by_cases hc : ab.1 + y = x + ab.2
    · simp [C, hc, hab]
    · have hsy : ab ∈ S ×ˢ Y := hab
      have hm := Finset.mem_product.mp hsy
      simp [hm.1, hm.2, ha, hb, hc]
  have hT := Finset.card_le_card huv
  have h1 := Finset.card_union_le (poolValid S Y x y) A
  have h2 := Finset.card_union_le (poolValid S Y x y ∪ A) B
  have h3 := Finset.card_union_le (poolValid S Y x y ∪ A ∪ B) C
  have hA : A.card ≤ Fintype.card G := fixed_fst_card T x
  have hB : B.card ≤ Fintype.card G := fixed_snd_card T y
  have hC : C.card ≤ Fintype.card G := diagonal_card T x y
  have hTc : T.card = S.card * Y.card := Finset.card_product _ _
  omega

private def affected (S Y : Finset G) (x y d : G) : Finset (G × G) :=
  ((S ×ˢ Y).filter (fun ab => ab.1 + y = d)) ∪
  ((S ×ˢ Y).filter (fun ab => x + ab.2 = d)) ∪
  ((S ×ˢ Y).filter (fun ab => ab.1 + ab.2 = d))

private theorem affected_card (S Y : Finset G) (x y d : G) :
    (affected S Y x y d).card ≤ 3 * Fintype.card G := by
  have hA : ((S ×ˢ Y).filter (fun ab => ab.1 + y = d)).card ≤ Fintype.card G := by
    apply card_le_univ_of_snd
    intro a ha b hb heq
    have ha' := (Finset.mem_filter.mp (show a ∈ (S ×ˢ Y).filter (fun ab => ab.1 + y = d) from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ (S ×ˢ Y).filter (fun ab => ab.1 + y = d) from hb)).2
    exact Prod.ext (add_right_cancel (ha'.trans hb'.symm)) heq
  have hB : ((S ×ˢ Y).filter (fun ab => x + ab.2 = d)).card ≤ Fintype.card G := by
    apply card_le_univ_of_fst
    intro a ha b hb heq
    have ha' := (Finset.mem_filter.mp (show a ∈ (S ×ˢ Y).filter (fun ab => x + ab.2 = d) from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ (S ×ˢ Y).filter (fun ab => x + ab.2 = d) from hb)).2
    exact Prod.ext heq (add_left_cancel (ha'.trans hb'.symm))
  have hC := sum_fiber_card (S ×ˢ Y) d
  unfold affected
  have h1 := Finset.card_union_le ((S ×ˢ Y).filter (fun ab => ab.1 + y = d))
      ((S ×ˢ Y).filter (fun ab => x + ab.2 = d))
  have h2 := Finset.card_union_le (((S ×ˢ Y).filter (fun ab => ab.1 + y = d)) ∪
      ((S ×ˢ Y).filter (fun ab => x + ab.2 = d))) ((S ×ˢ Y).filter (fun ab => ab.1 + ab.2 = d))
  omega

omit [Fintype G] in
private theorem good_sdiff_subset {P Q S Y : Finset G} {x y d : G}
    (h : OneCoordinate P Q d) :
    poolGood P S Y x y \ poolGood Q S Y x y ⊆ affected S Y x y d := by
  intro ab hab
  obtain ⟨hp, hq⟩ := Finset.mem_sdiff.mp hab
  rw [mem_poolGood] at hp hq
  obtain ⟨ha,hb,hax,hby,hneq,hp1,hp2,hp3⟩ := hp
  by_cases h1 : ab.1 + y = d
  · simp [affected, ha, hb, h1]
  by_cases h2 : x + ab.2 = d
  · simp [affected, ha, hb, h2]
  by_cases h3 : ab.1 + ab.2 = d
  · simp [affected, ha, hb, h3]
  exfalso
  apply hq
  exact ⟨ha,hb,hax,hby,hneq,(h _ h1).mp hp1,(h _ h2).mp hp2,
    fun hm => hp3 ((h _ h3).mpr hm)⟩

/-- The bounded-difference constant for one pool bit is exactly at most `3|G|`. -/
theorem poolGood_boundedDiff {P Q S Y : Finset G} {x y d : G}
    (h : OneCoordinate P Q d) :
    |((poolGood P S Y x y).card : ℝ) - ((poolGood Q S Y x y).card : ℝ)| ≤
      3 * (Fintype.card G : ℝ) := by
  have hPQ := le_trans (Finset.card_le_card (good_sdiff_subset (S := S) (Y := Y)
    (x := x) (y := y) h)) (affected_card S Y x y d)
  have hQP := le_trans (Finset.card_le_card (good_sdiff_subset (S := S) (Y := Y)
    (x := x) (y := y) h.symm)) (affected_card S Y x y d)
  have h1 : (poolGood P S Y x y).card ≤ 3 * Fintype.card G + (poolGood Q S Y x y).card :=
    le_trans Finset.card_le_card_sdiff_add_card (Nat.add_le_add_right hPQ _)
  have h2 : (poolGood Q S Y x y).card ≤ 3 * Fintype.card G + (poolGood P S Y x y).card :=
    le_trans Finset.card_le_card_sdiff_add_card (Nat.add_le_add_right hQP _)
  have h1r : ((poolGood P S Y x y).card : ℝ) ≤ 3 * (Fintype.card G : ℝ) + ((poolGood Q S Y x y).card : ℝ) := by exact_mod_cast h1
  have h2r : ((poolGood Q S Y x y).card : ℝ) ≤ 3 * (Fintype.card G : ℝ) + ((poolGood P S Y x y).card : ℝ) := by exact_mod_cast h2
  apply abs_le.mpr
  constructor <;> linarith

end DenseCyclicSums
