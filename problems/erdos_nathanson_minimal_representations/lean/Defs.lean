module
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace MinimalBasis

def Rep (A : Set ℕ) (h n : ℕ) (s : Multiset ℕ) : Prop :=
  s.card = h ∧ s.sum = n ∧ ∀ x ∈ s, x ∈ A

def AtLeastReps (A : Set ℕ) (h n k : ℕ) : Prop :=
  ∃ S : Finset (Multiset ℕ), k ≤ S.card ∧ ∀ s ∈ S, Rep A h n s

theorem Rep.mono {A B : Set ℕ} (hAB : A ⊆ B)
    {h n : ℕ} {s : Multiset ℕ} (hs : Rep A h n s) : Rep B h n s :=
  ⟨hs.1, hs.2.1, fun x hx => hAB (hs.2.2 x hx)⟩

theorem AtLeastReps.mono {A B : Set ℕ} (hAB : A ⊆ B)
    {h n k : ℕ} (hs : AtLeastReps A h n k) : AtLeastReps B h n k := by
  obtain ⟨S,hS,hR⟩ := hs
  exact ⟨S,hS,fun s hs => (hR s hs).mono hAB⟩

theorem rep_mem_le {A : Set ℕ} {h n x : ℕ} {s : Multiset ℕ}
    (hs : Rep A h n s) (hx : x ∈ s) : x ≤ n := by
  rw [← hs.2.1]
  nth_rw 1 [← Multiset.cons_erase hx]
  simp

end MinimalBasis
