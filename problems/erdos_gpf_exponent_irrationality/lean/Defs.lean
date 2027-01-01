module

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

@[expose] public section

namespace ErdosGPF

open Finset

/-- The exceptional convention P(1)=1 is Mathlib's explicit value; changing
this one summand changes the series by a rational number only. -/
def shifted (n : ℕ) : ℕ := n + n.maxPrimeFac

def expn (n : ℕ) : ℕ := shifted (n+1)

def coeff (k : ℕ) : ℕ := ((Ico 1 (k+1)).filter (fun n => shifted n = k)).card

def coeffSumAP (M r X : ℕ) : ℕ :=
  ∑ k ∈ (range (X+1)).filter (fun k => k % M = r), coeff k

def supportAP (M r X : ℕ) : ℕ :=
  ((range (X+1)).filter (fun k => k % M = r ∧ 0 < coeff k)).card

def doubleCount (X : ℕ) : ℕ :=
  ((range (X+1)).filter (fun k => 2 ≤ coeff k)).card

theorem shifted_ge (n : ℕ) : n ≤ shifted n := by unfold shifted; omega

theorem index_le_expn (n : ℕ) : n+1 ≤ expn n := shifted_ge _

theorem index_lt_expn (n : ℕ) : n < expn n := by have := index_le_expn n; omega

theorem coeff_eq_range (k : ℕ) :
    coeff k = ((range k).filter (fun n => expn n = k)).card := by
  classical
  unfold coeff
  symm
  apply card_bij (fun n _ => n+1)
  · intro n hn
    simp only [mem_filter, mem_range, mem_Ico] at hn ⊢
    have h := hn.1
    exact ⟨⟨by omega,by omega⟩,hn.2⟩
  · intro a ha b hb he
    omega
  · intro b hb
    simp only [mem_filter, mem_Ico] at hb
    refine ⟨b-1, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega,?_⟩
    change shifted (b-1+1) = k
    rw [show b-1+1=b by omega]
    exact hb.2

theorem coeff_le (k : ℕ) : coeff k ≤ k := by
  rw [coeff_eq_range]
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem coeff_pos_expn (n : ℕ) : 0 < coeff (expn n) := by
  rw [coeff_eq_range]
  exact card_pos.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr (index_lt_expn n),rfl⟩⟩

/-- Exact preimage count for any finite set of exponents bounded by X. -/
theorem sum_coeff_fiber (S : Finset ℕ) (X : ℕ) (hS : ∀ k ∈ S, k ≤ X) :
    ∑ k ∈ S, coeff k = ((range X).filter (fun n => expn n ∈ S)).card := by
  calc
    _ = ∑ k ∈ S, ((range X).filter (fun n => expn n = k)).card := by
      apply sum_congr rfl
      intro k hk
      rw [coeff_eq_range]
      congr 1
      ext n
      simp only [mem_filter,mem_range]
      constructor
      · rintro ⟨hn,he⟩
        exact ⟨hn.trans_le (hS k hk),he⟩
      · rintro ⟨_,he⟩
        exact ⟨by rw [← he]; exact index_lt_expn n,he⟩
    _ = _ := sum_card_fiberwise_eq_card_filter _ _ _

theorem coeff_prefix_le (X : ℕ) : ∑ k ∈ range (X+1), coeff k ≤ X := by
  rw [sum_coeff_fiber _ X (by intro k hk; exact Nat.le_of_lt_succ (mem_range.mp hk))]
  exact (card_filter_le _ _).trans_eq (card_range _)

end ErdosGPF
