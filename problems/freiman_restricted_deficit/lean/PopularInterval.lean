module

public import problems.freiman_restricted_deficit.lean.Headline
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

@[expose] public section


namespace FreimanRestricted.Popular
open Finset
open scoped BigOperators

/-- First coordinates of all ordered pairs in A² with sum s. -/
def fiber (A : Finset ℤ) (s : ℤ) : Finset ℤ := A.filter (fun a => s-a∈A)

@[simp] lemma mem_fiber {A : Finset ℤ} {s a : ℤ} :
    a ∈ fiber A s ↔ a∈A ∧ s-a∈A := by simp [fiber]

def reps (A : Finset ℤ) (s : ℤ) : ℕ := (fiber A s).card

/-- Arbitrary tie-breaking among the most represented sum fibers is permitted. -/
def IsPopular (A S : Finset ℤ) : Prop :=
  ∀ s ∈ S, 0<reps A s ∧ ∀ t ∉ S, reps A t ≤ reps A s

def punctured (N : ℤ) : Finset ℤ := (Icc (-N) (N-1)).erase 0

@[simp] lemma mem_punctured {N a : ℤ} :
    a∈punctured N ↔ a≠0 ∧ -N≤a ∧ a≤N-1 := by simp [punctured]

lemma card_punctured (N : ℤ) (hN : 3≤N) : (punctured N).card=(2*N-1).toNat := by
  rw [punctured, card_erase_of_mem (by simp; omega), Int.card_Icc]
  omega

def central (N s : ℤ) : Finset ℤ := Icc (max (-N) (s-(N-1))) (min (N-1) (s+N))

lemma fiber_eq (N s : ℤ) :
    fiber (punctured N) s=((central N s).erase 0).erase s := by
  ext a
  simp only [mem_fiber,mem_punctured,central,mem_erase,mem_Icc, max_le_iff, le_min_iff]
  constructor <;> intro H <;> omega

lemma card_central (N s : ℤ) :
    (central N s).card=(2*N-|s+1|).toNat := by
  rw [central,Int.card_Icc]
  by_cases hs : 0≤s+1
  · rw [abs_of_nonneg hs,max_eq_right (by omega), min_eq_left (by omega)]
    congr 1
    omega
  · rw [abs_of_neg (by omega : s+1<0),max_eq_left (by omega),min_eq_right (by omega)]
    congr 1
    omega

lemma zero_mem_central {N s : ℤ} (hN : 3≤N) (hs : -N≤s ∧ s≤N-1) :
    0∈central N s := by
  simp only [central,mem_Icc,max_le_iff,le_min_iff]
  omega

lemma subone_mem_erase_central {N s : ℤ} (_hN : 3≤N)
    (hs : -N≤s ∧ s≤N-1) (hs0 : s≠0) : s ∈ (central N s).erase 0 := by
  simp only [central,mem_erase,mem_Icc,max_le_iff,le_min_iff]
  omega

lemma reps_zero (N : ℤ) (hN : 3≤N) : reps (punctured N) 0=(2*N-2).toNat := by
  rw [reps,fiber_eq, erase_idem, card_erase_of_mem (zero_mem_central hN (by omega)),
    card_central,show |(0:ℤ)+1|=1 by decide]
  omega

lemma reps_neg_one (N : ℤ) (hN : 3≤N) : reps (punctured N) (-1)=(2*N-2).toNat := by
  rw [reps,fiber_eq,card_erase_of_mem (subone_mem_erase_central hN (by omega) (by decide)),
    card_erase_of_mem (zero_mem_central hN (by omega)),card_central,show |(-1:ℤ)+1|=0 by decide]
  omega

lemma reps_other (N s : ℤ) (hN : 3≤N) (hs0 : s≠0) (hs1 : s≠ -1) :
    reps (punctured N) s≤(2*N-3).toNat := by
  rw [reps,fiber_eq]
  by_cases h : s = -2
  · subst s
    rw [card_erase_of_mem (subone_mem_erase_central hN (by omega) (by decide)),
      card_erase_of_mem (zero_mem_central hN (by omega)),card_central,
      show |(-2:ℤ)+1|=1 by decide]
    omega
  by_cases hnear : s = -3 ∨ s=1
  · apply (card_le_card (erase_subset _ _)).trans
    rw [card_erase_of_mem (zero_mem_central hN (by omega)),card_central]
    have habs : |s+1|=2 := by rcases hnear with h | h <;> rw [h] <;> decide
    rw [habs]
    omega
  · have H := (card_le_card (erase_subset s ((central N s).erase 0))).trans
      (card_le_card (erase_subset 0 (central N s)))
    rw [card_central] at H
    have habs : 3≤|s+1| := by
      by_cases hp : 0≤s+1
      · rw [abs_of_nonneg hp]; omega
      · rw [abs_of_neg (by omega : s+1<0)]; omega
    omega

lemma reps_le (N s : ℤ) (hN : 3≤N) : reps (punctured N) s≤(2*N-2).toNat := by
  by_cases hs0 : s=0
  · subst s; rw [reps_zero N hN]
  by_cases hs1 : s= -1
  · subst s; rw [reps_neg_one N hN]
  · have h := reps_other N s hN hs0 hs1
    omega

lemma top_exact (N s : ℤ) (hN : 3≤N) :
    reps (punctured N) s=(2*N-2).toNat ↔ s=0 ∨ s= -1 := by
  constructor
  · intro h
    by_contra! h'
    have hlt := reps_other N s hN h'.1 h'.2
    omega
  · rintro (rfl | rfl)
    · exact reps_zero N hN
    · exact reps_neg_one N hN

#print axioms top_exact
end FreimanRestricted.Popular
