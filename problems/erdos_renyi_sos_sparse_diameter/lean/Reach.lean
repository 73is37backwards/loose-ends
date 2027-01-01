module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
@[expose] public section

namespace ERSGolden

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem reachSet_zero (u : V) : reachSet G 0 u = {u} := by
  ext v
  rw [mem_reachSet, Walk.exists_length_eq_zero_iff, Finset.mem_singleton]
  exact eq_comm

theorem reachSet_succ (j : ℕ) (u : V) :
    reachSet G (j+1) u = (G.neighborFinset u).biUnion (reachSet G j) := by
  classical
  ext v
  simp only [mem_reachSet, Finset.mem_biUnion, G.mem_neighborFinset]
  constructor
  · rintro ⟨p,hp⟩
    cases p with
    | nil => simp at hp
    | cons h q =>
      exact ⟨_,h,q, by simpa using hp⟩
  · rintro ⟨w,h,q,hq⟩
    exact ⟨Walk.cons h q, by simp [hq]⟩

theorem reachSet_card_pow {k : ℕ} (hG : degreeBound G k) (j : ℕ) (u : V) :
    (reachSet G j u).card ≤ k^j := by
  induction j generalizing u with
  | zero => simp [reachSet_zero]
  | succ j ih =>
    rw [reachSet_succ]
    calc
      _ ≤ ∑ v ∈ G.neighborFinset u, (reachSet G j v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ G.neighborFinset u, k^j := Finset.sum_le_sum (fun v _ => ih v)
      _ = G.degree u * k^j := by simp
      _ ≤ k^(j+1) := by rw [pow_succ, Nat.mul_comm (k^j) k]; exact Nat.mul_le_mul_right _ (hG u)

theorem reachSet_card_le {k : ℕ} (hG : degreeBound G k) (j : ℕ) (u : V) :
    (reachSet G (j+1) u).card ≤ G.degree u * k^j := by
  rw [reachSet_succ]
  calc
    _ ≤ ∑ v ∈ G.neighborFinset u, (reachSet G j v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ G.neighborFinset u, k^j := Finset.sum_le_sum (fun v _ => reachSet_card_pow G hG j v)
    _ = _ := by simp

end ERSGolden
