module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
open scoped BigOperators
open Finset

namespace AleskerMoment

noncomputable section

def planarSignedSum (s : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j∈range N, ∑ i∈range j, (-1:ℝ)^(j-i-1)*(s j-s i)

theorem alternating_even_real (r : ℕ) :
    (∑ k∈range (2*r),(-1:ℝ)^k)=0 := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [show 2*r.succ=(2*r+1)+1 by omega,Finset.sum_range_succ,
        Finset.sum_range_succ,ih,pow_succ]
      ring

/-- Adding the last two sorted planar directions changes the signed basis
sum by exactly their slope gap. All older cross terms cancel. -/
theorem planarSignedSum_step (s : ℕ → ℝ) (r : ℕ) :
    planarSignedSum s (2*r+2)=planarSignedSum s (2*r)+(s (2*r+1)-s (2*r)) := by
  unfold planarSignedSum
  rw [show 2*r+2=(2*r+1)+1 by omega,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ]
  have hlast : (-1:ℝ)^(2*r+1-2*r-1)*(s (2*r+1)-s (2*r))
      =s (2*r+1)-s (2*r) := by
    rw [show 2*r+1-2*r-1=0 by omega,pow_zero,one_mul]
  rw [hlast]
  have hcross :
      (∑ i∈range (2*r),(-1:ℝ)^(2*r-i-1)*(s (2*r)-s i))+
      (∑ i∈range (2*r),(-1:ℝ)^(2*r+1-i-1)*(s (2*r+1)-s i)) =0 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i∈range (2*r), (-1:ℝ)^(2*r-i-1)*(s (2*r)-s (2*r+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h : i<2*r := mem_range.mp hi
        rw [show 2*r+1-i-1=(2*r-i-1)+1 by omega,pow_succ]
        ring
      _ = (∑ i∈range (2*r),(-1:ℝ)^(2*r-i-1))*(s (2*r)-s (2*r+1)) := by
        rw [Finset.sum_mul]
      _ = 0 := by
        rw [show (∑ i∈range (2*r),(-1:ℝ)^(2*r-i-1))=0 by
          calc
            _ = ∑ i∈range (2*r),(-1:ℝ)^(2*r-1-i) := by
              apply Finset.sum_congr rfl
              intro i hi
              congr 1
              omega
            _ = ∑ i∈range (2*r),(-1:ℝ)^i := Finset.sum_range_reflect _ _
            _ = 0 := alternating_even_real r,
          zero_mul]
  linarith only [hcross]

theorem planarSignedSum_gaps (s : ℕ → ℝ) (r : ℕ) :
    planarSignedSum s (2*r) = ∑ k∈range r, (s (2*k+1)-s (2*k)) := by
  induction r with
  | zero => simp [planarSignedSum]
  | succ r ih =>
      rw [show 2*r.succ=2*r+2 by omega,planarSignedSum_step,ih,
        Finset.sum_range_succ]

theorem planarSignedSum_nonneg (s : ℕ → ℝ) (r : ℕ)
    (hs : ∀ i < 2*r, s i≤s (i+1)) : 0≤planarSignedSum s (2*r) := by
  rw [planarSignedSum_gaps]
  apply Finset.sum_nonneg
  intro i hi
  exact sub_nonneg.mpr (hs _ (by have := mem_range.mp hi; omega))

/-- The dual linear interpolant to the parabola at slopes sᵢ,sⱼ. -/
theorem parabola_residual (x si sj sl : ℝ) :
    x*sl^2 - ((-si*sj)*x+(si+sj)*(x*sl)) = x*(sl-si)*(sl-sj) := by
  ring

theorem planar_residual_neg {x si sj sl : ℝ} (hx : 0<x)
    (hi : si<sl) (hj : sl<sj) :
    x*(sl-si)*(sl-sj)<0 := by
  exact mul_neg_of_pos_of_neg (mul_pos hx (sub_pos.mpr hi)) (sub_neg.mpr hj)

theorem planar_residual_pos_left {x si sj sl : ℝ} (hx : 0<x)
    (hi : sl<si) (hj : si<sj) :
    0<x*(sl-si)*(sl-sj) := by
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx (sub_neg.mpr hi))
    (sub_neg.mpr (hi.trans hj))

theorem planar_residual_pos_right {x si sj sl : ℝ} (hx : 0<x)
    (hi : si<sj) (hj : sj<sl) :
    0<x*(sl-si)*(sl-sj) := by
  exact mul_pos (mul_pos hx (sub_pos.mpr (hi.trans hj))) (sub_pos.mpr hj)

end

#print axioms planarSignedSum_step
#print axioms planarSignedSum_gaps
#print axioms planarSignedSum_nonneg

end AleskerMoment
