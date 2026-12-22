module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
open scoped BigOperators
open Finset

namespace DivPairsFast

def D : ℕ := 1000000000
def T : ℕ := 1000000
def eligible (skip q : ℕ) : Prop := 2 ≤ q ∧ (skip=0 ∨ q%skip≠0)
instance (skip q : ℕ) : Decidable (eligible skip q) := inferInstanceAs (Decidable (2≤q ∧ (skip=0 ∨ q%skip≠0)))
def W (m : ℕ) : ℕ := D/m - (D/(m+1)+1)
def certQ (M skip : ℕ) : ℕ := ∑ q∈(Icc 2 M).filter (eligible skip), (T*q.totient/q) * ∑ t∈Icc 1 (M/q), W (q*t)

def phi (q : ℕ) : ℕ := ((List.range q).filter (fun r => r.gcd q = 1)).length

theorem phi_eq_totient (q : ℕ) : phi q=q.totient := by
  unfold phi Nat.totient
  rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp [Nat.Coprime,Nat.gcd_comm]

theorem list_range_sum_eq {R : Type*} [AddCommMonoid R] (f : ℕ→R) (n : ℕ) :
    ((List.range n).map f).sum=∑ i∈range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

def row (M skip q : ℕ) : ℕ :=
  if eligible skip q then (T*phi q/q) * ((List.range (M/q)).map (fun i=>W (q*(i+1)))).sum else 0

def chunk (M skip start len : ℕ) : ℕ := ((List.range len).map fun i=>row M skip (start+i)).sum

theorem chunk_add (M skip s a b : ℕ) : chunk M skip s (a+b)=chunk M skip s a+chunk M skip (s+a) b := by
  unfold chunk
  simp only [list_range_sum_eq,sum_range_add,Nat.add_assoc]

theorem range_Icc_shift (a b : ℕ) (hab : a≤b+1) (f : ℕ→ℕ) :
    (∑ i∈range (b+1-a), f (a+i)) = ∑ i∈Icc a b, f i := by
  apply Finset.sum_bij (fun i _=>a+i)
  · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
  · intro i hi j hj h; omega
  · intro j hj; simp only [mem_Icc] at hj; exact ⟨j-a,by simp; omega,by omega⟩
  · simp

theorem chunk_eq_certQ (M skip : ℕ) (hM : 2≤M) : chunk M skip 2 (M-1)=certQ M skip := by
  unfold chunk certQ
  rw [list_range_sum_eq,show M-1=M+1-2 by omega,range_Icc_shift 2 M (by omega)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  unfold row
  have hsum : (∑ i∈range (M/q), W (q*(i+1))) = ∑ t∈Icc 1 (M/q), W (q*t) := by
    simpa [Nat.add_comm] using range_Icc_shift 1 (M/q) (Nat.succ_le_succ (Nat.zero_le _)) (fun t => W (q*t))
  split_ifs
  · rw [phi_eq_totient,list_range_sum_eq,hsum]
  · rfl

end DivPairsFast
