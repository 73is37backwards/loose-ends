module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

@[expose] public section
namespace Occupancy
theorem primeEnumeration_exists : Nonempty (ℕ≃Nat.Primes) := by
  obtain ⟨f,hf⟩:=Function.Embedding.schroeder_bernstein
    (Infinite.natEmbedding Nat.Primes).injective (show Function.Injective (fun p:Nat.Primes=>p.val) from Subtype.val_injective)
  exact ⟨Equiv.ofBijective f hf⟩
noncomputable def primeEnumeration : ℕ≃Nat.Primes := Classical.choice primeEnumeration_exists
#print axioms primeEnumeration
end Occupancy

