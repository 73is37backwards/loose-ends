module

public import Mathlib

@[expose] public section
open Finset
namespace FibStride

def quad {R : Type*} [CommRing R] (c s : ℤ) (u : ℕ → R) (i : ℕ) : R :=
  u (i+2) - (c:R) * u (i+1) + (s:R) * u i

def applyRec {R : Type*} [CommRing R] : List (ℤ × ℤ) → (ℕ → R) → ℕ → R
  | [], u => u
  | (c,s)::cs, u => quad c s (applyRec cs u)

def evalRec {R : Type*} [CommRing R] (x : R) : List (ℤ × ℤ) → R
  | [] => 1
  | (c,s)::cs => (x^2 - (c:R)*x + (s:R)) * evalRec x cs

theorem rec_geom {R : Type*} [CommRing R] (cs : List (ℤ × ℤ)) (a x : R) (i : ℕ) :
    applyRec cs (fun j => a*x^j) i = evalRec x cs * (a*x^i) := by
  induction cs generalizing i with
  | nil => simp [applyRec, evalRec]
  | cons p ps ih =>
    obtain ⟨c,s⟩ := p
    simp only [applyRec, quad, ih, evalRec, pow_add]
    ring

theorem rec_sum {R : Type*} [CommRing R] {α : Type*} (cs : List (ℤ × ℤ))
    (S : Finset α) (u : α → ℕ → R) (i : ℕ) :
    applyRec cs (fun j => ∑ a ∈ S, u a j) i = ∑ a ∈ S, applyRec cs (u a) i := by
  induction cs generalizing i with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨c,s⟩ := p
    simp only [applyRec, quad, ih, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]

theorem rec_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (cs : List (ℤ × ℤ)) (u : ℕ → R) (i : ℕ) :
    f (applyRec cs u i) = applyRec cs (fun j => f (u j)) i := by
  induction cs generalizing i with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨c,s⟩ := p
    simp [applyRec, quad, ih]

theorem eval_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (cs : List (ℤ × ℤ)) (x : R) :
    f (evalRec x cs) = evalRec (f x) cs := by
  induction cs with
  | nil => simp [evalRec]
  | cons p ps ih =>
    obtain ⟨c,s⟩ := p
    simp [evalRec, ih]

theorem rec_periodic {R : Type*} [CommRing R] (cs : List (ℤ × ℤ))
    {u : ℕ → R} {T : ℕ} (h : Function.Periodic u T) : Function.Periodic (applyRec cs u) T := by
  induction cs with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨c,s⟩ := p
    intro i
    simp only [applyRec, quad]
    rw [show i+T+2=i+2+T by omega, show i+T+1=i+1+T by omega, ih, ih, ih]

theorem period_sum_shift {R : Type*} [CommRing R] {u : ℕ → R} {T : ℕ}
    (h : Function.Periodic u T) (j : ℕ) :
    ∑ i ∈ range T, u (i+j) = ∑ i ∈ range T, u i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hshift : ∑ i ∈ range (T+1), u (i+j) =
        (∑ i ∈ range T, u (i+j)) + u (T+j) := sum_range_succ _ _
    rw [sum_range_succ'] at hshift
    simp only [zero_add] at hshift
    rw [add_comm T j, h j] at hshift
    have hh : (∑ k ∈ range T, u (k + 1 + j)) =
        ∑ k ∈ range T, u (k+j) := by
      exact add_right_cancel hshift
    rw [← ih]
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using hh


theorem rec_sum_period {R : Type*} [CommRing R] (cs : List (ℤ × ℤ))
    {u : ℕ → R} {T : ℕ} (h : Function.Periodic u T) :
    (∑ i ∈ range T, applyRec cs u i) = evalRec (1:R) cs * ∑ i ∈ range T, u i := by
  induction cs with
  | nil => simp [applyRec, evalRec]
  | cons p ps ih =>
    obtain ⟨c,s⟩ := p
    have hp := rec_periodic ps h
    simp only [applyRec, quad, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, evalRec, one_pow, mul_one]
    rw [period_sum_shift hp 2, period_sum_shift hp 1, ih]
    ring

theorem eval_zero_of_mem {R : Type*} [CommRing R] (cs : List (ℤ × ℤ))
    (p : ℤ × ℤ) (x : R) (hm : p ∈ cs)
    (hz : x^2 - (p.1:R)*x + (p.2:R) = 0) : evalRec x cs = 0 := by
  induction cs with
  | nil => simp at hm
  | cons q qs ih =>
    obtain ⟨c,s⟩ := q
    simp only [List.mem_cons] at hm
    rcases hm with he | hm
    · subst p
      simp only [evalRec, hz, zero_mul]
    · simp [evalRec, ih hm]

end FibStride
