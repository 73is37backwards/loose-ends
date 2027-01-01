module
public import problems.pomerance_prime_support.lean.Core
@[expose] public section

namespace Pomerance
open Finset

/-- Banks–Freiberg–Turnage-Butterbaugh, arXiv:1311.7003v3,
Corollary 1, proof on p. 4. Their fixed offsets 2^ν_j for m+1 consecutive
primes are translated by their first offset. D consists of the first m
translated offsets, H is their last, and g is the last prime gap. -/
def PublishedFixedPrimeRun : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ D : Finset ℕ, ∃ H g : ℕ,
    D.card = m ∧ 0 ∈ D ∧ H ∈ D ∧ (∀ d ∈ D, d ≤ H) ∧ H < g ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (∀ d ∈ insert (H+g) D, Nat.Prime (n+d)) ∧
      (∀ l : ℕ, n ≤ l → l ≤ n+H+g → Nat.Prime l →
        l ∈ (insert (H+g) D).image (fun d => n+d))

/-- The fixed-offset consecutive-prime runs imply the cluster premise,
including the harmless cases m=0 and m=1. -/
theorem cluster_of_fixed_run (published : PublishedFixedPrimeRun) : PrimeCluster := by
  intro m
  obtain ⟨D,H,g,hD,h0,hH,hDle,hHg,run⟩ := published (max m 2) (le_max_right _ _)
  refine ⟨H,g,hHg,?_⟩
  intro N
  obtain ⟨n,hn,hp,hall⟩ := run N
  let p := n+H
  have hp0 : Nat.Prime p := hp H (Finset.mem_insert_of_mem hH)
  have hp1 : Nat.Prime (p+g) := by
    simpa [p,Nat.add_assoc] using hp (H+g) (Finset.mem_insert_self _ _)
  have hpnext : ∀ l, p < l → Nat.Prime l → p+g ≤ l := by
    intro l hl hpl
    by_contra! hlt
    obtain ⟨d,hd,hdl⟩ := Finset.mem_image.mp (hall l (by omega) (by omega) hpl)
    rcases Finset.mem_insert.mp hd with he|he
    · omega
    · have h := hDle d he
      omega
  have hsub : D.image (fun d => n+d) ⊆ p.primesLE.filter (fun l => p-H ≤ l) := by
    intro l hl
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨by have := hDle d hd; omega,hp d (Finset.mem_insert_of_mem hd)⟩,by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective D (fun a b hab => by omega),hD] at hcard
  exact ⟨p,by omega,hp0,hp1,hpnext,(le_max_left m 2).trans hcard⟩

/-- Pomerance's original 1979 companion conjecture follows from the
published fixed-offset run theorem, with PNT already proved in Mathlib.
The statement does not show it, but the witness `x` is a prime square `p * p`
(see `original_companion`), so that `x.sqrt = p`. -/
theorem companion_from_published_run (published : PublishedFixedPrimeRun) :
    ∀ m X : ℕ, ∃ x : ℕ, X ≤ x ∧
      m+originalF (x.primeCounting+1) x ≤ 2*x.sqrt.primeCounting :=
  original_companion (cluster_of_fixed_run published)

end Pomerance
