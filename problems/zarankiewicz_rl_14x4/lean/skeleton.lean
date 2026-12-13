module

public import Mathlib.Data.Fintype.Pi
public import problems.zarankiewicz_rl_14x4.lean.rw3

/-!
# The dot skeleton and the cell budget

The row inequality is checked for the sixteen possible dot masks. The
global bound, its equality cases and the reduction to a perfect matching
are proved for arbitrary boards, not by testing the displayed example.
-/

@[expose] public section

namespace ZarankiewiczRL

open Finset
variable {m : ℕ} (d : Board m)

abbrev ColPair := Fin 4 × Fin 4

def colPairs : Finset ColPair := univ.filter (fun p => p.1 < p.2)

theorem colPairs_card : colPairs.card = 6 := by decide +kernel

def rowDots (i : Fin m) : ℕ := (univ.filter fun a => d (i,a) = 1).card

def hit (i : Fin m) (p : ColPair) : ℕ :=
  if d (i,p.1) = 1 ∧ d (i,p.2) = 1 then 1 else 0

def rowPairs (i : Fin m) : ℕ := ∑ p ∈ colPairs, hit d i p

def pairRows (p : ColPair) : ℕ := ∑ i, hit d i p

private theorem four_col_masks :
    ∀ f : Fin 4 → Bool,
    let k := (univ.filter fun i => f i = true).card
    let r := ∑ p ∈ colPairs, if f p.1 = true ∧ f p.2 = true then 1 else 0
    k ≤ r + 1 ∧ (k = r + 1 ↔ k = 1 ∨ k = 2) := by
  decide +kernel

theorem row_bound (i : Fin m) :
    rowDots d i ≤ rowPairs d i + 1 ∧
    (rowDots d i = rowPairs d i + 1 ↔ rowDots d i = 1 ∨ rowDots d i = 2) := by
  simpa only [rowDots, rowPairs, hit, decide_eq_true_eq] using
    four_col_masks (fun a => decide (d (i,a) = 1))

theorem dot_sum : (∑ i, rowDots d i) = dotCount d := by
  simp only [rowDots, dotCount, card_filter, Fintype.sum_prod_type]

theorem incidence : (∑ i, rowPairs d i) = ∑ p ∈ colPairs, pairRows d p :=
  Finset.sum_comm

theorem pair_rows_eq (p : ColPair) : pairRows d p =
    (univ.filter fun i => d (i,p.1) = 1 ∧ d (i,p.2) = 1).card := by
  simp only [pairRows, hit, card_filter]

variable {d}

theorem C4Free.pair_rows_le (h : C4Free d) (p : ColPair) (hp : p ∈ colPairs) :
    pairRows d p ≤ 1 := by
  rw [pair_rows_eq]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,ia,ib⟩ := mem_filter.mp hi
  obtain ⟨_,ja,jb⟩ := mem_filter.mp hj
  by_contra hn
  exact h i j p.1 p.2 hn (ne_of_lt (mem_filter.mp hp).2) ia ib ja jb

theorem C4Free.pair_sum_le (h : C4Free d) : (∑ i, rowPairs d i) ≤ 6 := by
  rw [incidence]
  have e := Finset.sum_le_sum h.pair_rows_le
  simpa [colPairs_card] using e

theorem row_sum_le (d : Board m) : dotCount d ≤ (∑ i, rowPairs d i) + m := by
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (row_bound d i).1)
  simpa [dot_sum, sum_add_distrib] using e

theorem C4Free.dot_le (h : C4Free d) : dotCount d ≤ m + 6 := by
  have := row_sum_le d
  have := h.pair_sum_le
  omega

theorem limited_of_count (h : dotCount d = m + 6) : Limited d :=
  fun _ e => e.dot_le.trans h.ge

/-- Equality in the dot bound forces every row to carry one or two
dots and every column pair to occur in exactly one row. -/
theorem skeleton (h : C4Free d) (hd : dotCount d = m + 6) :
    (∀ i, rowDots d i = 1 ∨ rowDots d i = 2) ∧
    (∀ a b : Fin 4, a < b → ∃! i, d (i,a) = 1 ∧ d (i,b) = 1) := by
  have ep : (∑ i, rowPairs d i) = 6 := by
    have := row_sum_le d
    have := h.pair_sum_le
    omega
  constructor
  · have eq : (∑ i, rowDots d i) = ∑ i, (rowPairs d i + 1) := by
      rw [dot_sum, sum_add_distrib, ep, hd]
      simp [add_comm]
    intro i
    apply (row_bound d i).2.mp
    exact (sum_eq_sum_iff_of_le (fun j _ => (row_bound d j).1)).mp eq i (mem_univ i)
  · have eq : (∑ p ∈ colPairs, pairRows d p) = ∑ _p ∈ colPairs, 1 := by
      rw [← incidence, ep]
      simp [colPairs_card]
    intro a b hab
    have hp : (a,b) ∈ colPairs := mem_filter.mpr ⟨mem_univ _,hab⟩
    have e := (sum_eq_sum_iff_of_le h.pair_rows_le).mp eq _ hp
    rw [pair_rows_eq] at e
    obtain ⟨i,hi⟩ := card_eq_one.mp e
    have ih : i ∈ univ.filter (fun j => d (j,a) = 1 ∧ d (j,b) = 1) := by
      rw [hi]
      exact mem_singleton_self _
    refine ⟨i,(mem_filter.mp ih).2,?_⟩
    intro j hj
    have hmem : j ∈ univ.filter (fun k => d (k,a) = 1 ∧ d (k,b) = 1) :=
      mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [hi] at hmem
    exact mem_singleton.mp hmem

theorem cell_accounting (d : Board m) : dotCount d + pairedCells d + holes d = m * 4 := by
  rw [dotCount, pairedCells, holes, card_filter, card_filter, card_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _x : Cell m, (1 : ℕ) := by
      apply sum_congr rfl
      intro x _
      split_ifs <;> omega
    _ = m * 4 := by simp [Cell, Fintype.card_prod]

theorem no_holes : Full d ↔ holes d = 0 := by
  simp [holes, card_eq_zero, Finset.ext_iff, Full]

theorem C4Free.edge_le (h : C4Free d) : edgeCount d ≤ (5*m + 6)/2 := by
  have := h.dot_le
  have := cell_accounting d
  unfold edgeCount
  omega

theorem full_of_38 {d : Board 14} (h : C4Free d) (e : 38 ≤ edgeCount d) :
    dotCount d = 20 ∧ Full d ∧ edgeCount d = 38 := by
  have := h.dot_le
  have := cell_accounting d
  rw [no_holes]
  unfold edgeCount at e ⊢
  omega

end ZarankiewiczRL
