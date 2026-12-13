module

public import problems.zarankiewicz_rl_14x4.lean.obstruction
public import problems.zarankiewicz_rl_14x4.lean.witness

/-!
# A matching problem equivalent to the exact value

The upper bound from the cell budget forces a proposed improvement on
37 to have a perfect matching of the 36 non-dot cells. This file does not
assume a value for the recursive-line number or a result from a search.
-/

@[expose] public section

namespace ZarankiewiczRL

open Finset
variable {m : ℕ} {d : Board m} {x : Cell m}

theorem Simple.mate (h : Simple d) (hx : 1 < d x) : ∃! y, Pair d x y := by
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (h x hx)
  have f : ∀ y, d y = d x ↔ y = a ∨ y = b := by
    intro y
    have := Finset.ext_iff.mp e y
    simpa using this
  have g : ∃ y, Pair d x y := by
    by_cases q : x = a
    · exact ⟨b,hx,((f b).mpr (.inr rfl)).symm,q ▸ ab⟩
    · exact ⟨a,hx,((f a).mpr (.inl rfl)).symm,q⟩
  obtain ⟨y,p⟩ := g
  exact ⟨y,p,fun _ q => h.unique q p⟩

def P (d : Board m) : Finset (Fin m) := univ.filter (fun i => rowDots d i = 2)
def S (d : Board m) : Finset (Fin m) := univ.filter (fun i => rowDots d i = 1)

/-- No closure test is built into the combinatorial search space. -/
structure Packed (d : Board m) : Prop where
  simple : Simple d
  free : C4Free d
  dots : dotCount d = m + 6
  full : Full d

theorem Packed.roles (h : Packed d) (i : Fin m) : rowDots d i = 1 ∨ rowDots d i = 2 :=
  (skeleton h.free h.dots).1 i

theorem Packed.card_P (h : Packed d) : (P d).card = 6 := by
  have hsum : (∑ i, rowDots d i) =
      ∑ i, ((if rowDots d i = 2 then 1 else 0) + 1) := by
    refine sum_congr rfl fun i _ => ?_
    have := h.roles i
    split <;> omega
  rw [dot_sum, h.dots, sum_add_distrib, ← card_filter] at hsum
  simpa [P, add_comm m] using hsum.symm

theorem Packed.card_S (h : Packed d) : (S d).card + 6 = m := by
  rw [← h.card_P, P, S, card_filter, card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _i : Fin m, (1 : ℕ) := by
      refine sum_congr rfl fun i _ => ?_
      have := h.roles i
      split_ifs <;> omega
    _ = m := by simp

theorem Packed.perfect (h : Packed d) (hx : d x ≠ 1) : ∃! y, Pair d x y := by
  have := h.full x
  exact h.simple.mate (by omega)

theorem Packed.cells (h : Packed d) : pairedCells d + 6 = 3*m := by
  have := h.dots
  have := no_holes.mp h.full
  have := cell_accounting d
  omega

theorem Packed.edges14 {d : Board 14} (h : Packed d) : edgeCount d = 38 := by
  unfold edgeCount
  have := h.dots
  have := h.cells
  omega

theorem Packed.admissible (h : Packed d) (a : Grounded d) : Admissible d :=
  ⟨h.simple,h.free,limited_of_count h.dots,rw3_iff_grounded.mpr a⟩

theorem exact_iff_no_perfect :
    Exact 14 37 ↔ ∀ d : Board 14, Packed d → ¬Grounded d := by
  constructor
  · intro h d p g
    have e := h.2 38 ⟨d,p.admissible g,p.edges14⟩
    omega
  · intro hn
    refine ⟨lower37,?_⟩
    rintro u ⟨d,a,rfl⟩
    by_contra v
    obtain ⟨dots,full,_⟩ := full_of_38 a.free (by omega)
    exact hn d ⟨a.simple,a.free,dots,full⟩ (rw3_iff_grounded.mp a.closure)

/-- The finite obstruction criterion, stated without a chosen matching order. -/
theorem exact_iff_traps :
    Exact 14 37 ↔ ∀ d : Board 14, Packed d →
      ∃ U, Trap d U ∧ ∃ x y, U x y := by
  rw [exact_iff_no_perfect]
  constructor
  · intro hn d p
    have h := hn d p
    unfold Grounded at h
    obtain ⟨x,hx⟩ := not_forall.mp h
    obtain ⟨y,hy⟩ := not_forall.mp hx
    exact ⟨_,residual_trap d,x,y,hy⟩
  · intro h d p g
    obtain ⟨_,t,x,y,c⟩ := h d p
    exact t.not_ground c (g x y)

end ZarankiewiczRL
