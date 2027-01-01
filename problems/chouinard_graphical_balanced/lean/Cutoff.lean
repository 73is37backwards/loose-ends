module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic
@[expose] public section

open Finset
namespace Chouinard.Sharp

variable {α : Type*} [DecidableEq α]

/-- The arithmetic propagation certificate: selected coordinates have nonnegative
weights and the total is either zero or L. A positive selected h would force total
L, leaving L-w h for all others. Coordinates already known false or too heavy to
fit in that remainder can be ignored. -/
theorem cutoff_zero (U Z : Finset α) (w : α → ℕ) (x : α → Bool) (L : ℕ)
    (hz : ∀ i ∈ Z, x i = false)
    (hs : (∑ i ∈ U, if x i then w i else 0) = 0 ∨
        (∑ i ∈ U, if x i then w i else 0) = L)
    (h : α) (hh : h ∈ U) (ha : 0 < w h)
    (hkill : L < w h ∨
      (∑ i ∈ (U.erase h).filter (fun i ↦ i ∉ Z ∧ w i ≤ L-w h), w i) < L-w h) :
    x h = false := by
  by_contra hn
  have hx : x h = true := Bool.eq_true_of_not_eq_false hn
  let f (i : α) : ℕ := if x i then w i else 0
  have hf : f h = w h := by simp [f,hx]
  have hsingle : f h ≤ ∑ i ∈ U, f i := by
    exact single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hh
  have htotal : (∑ i ∈ U, f i) = L := by
    rcases hs with h0|hL
    · change (∑ i ∈ U, f i) = 0 at h0
      omega
    · exact hL
  have hw : w h ≤ L := by omega
  have hrem : (∑ i ∈ U.erase h, f i) = L-w h := by
    have H := sum_erase_add U f hh
    omega
  have hbound : (∑ i ∈ U.erase h, f i) ≤
      ∑ i ∈ (U.erase h).filter (fun i ↦ i ∉ Z ∧ w i ≤ L-w h), w i := by
    rw [sum_filter]
    apply sum_le_sum
    intro i hi
    by_cases hxi : x i = true
    · have hnot : i ∉ Z := by
        intro hzi
        have := hz i hzi
        simp [hxi] at this
      have hsi : f i ≤ ∑ j ∈ U.erase h, f j := by
        exact single_le_sum (f:=f) (fun _ _ ↦ Nat.zero_le _) hi
      have hwi : w i ≤ L-w h := by
        simpa [f,hxi,hrem] using hsi
      simp [f,hxi,hnot,hwi]
    · have hfalse : x i = false := Bool.eq_false_of_not_eq_true hxi
      simp [f,hfalse]
  omega

end Chouinard.Sharp
