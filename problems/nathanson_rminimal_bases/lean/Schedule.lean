module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Tactic

@[expose] public section
namespace NathansonRMinimal
def recurCode (n : ℕ) : ℕ := (Nat.unpair n).1
theorem recurCode_unbounded (code N : ℕ) : ∃ n ≥ N, recurCode n = code :=
  ⟨Nat.pair code N, Nat.right_le_pair _ _, by simp [recurCode]⟩
noncomputable def recurFinset (n : ℕ) : Finset ℕ :=
  (Encodable.decode (recurCode n)).getD ∅
theorem recurFinset_unbounded (F : Finset ℕ) (N : ℕ) :
    ∃ n ≥ N, recurFinset n = F := by
  obtain ⟨n,hn,he⟩ := recurCode_unbounded (Encodable.encode F) N
  exact ⟨n,hn,by simp [recurFinset,he]⟩
theorem recurFinset_bounded (F : Finset ℕ) (N : ℕ) :
    ∃ n ≥ N, recurFinset n = F ∧ ∀ x ∈ F, x < n := by
  obtain ⟨n,hn,he⟩ := recurFinset_unbounded F (max N (F.sup id + 1))
  refine ⟨n,le_trans (le_max_left _ _) hn,he,?_⟩
  intro x hx
  have hh : x ≤ F.sup id := Finset.le_sup (f:=id) hx
  have hb : F.sup id + 1 ≤ n := (le_max_right _ _).trans hn
  omega
end NathansonRMinimal

