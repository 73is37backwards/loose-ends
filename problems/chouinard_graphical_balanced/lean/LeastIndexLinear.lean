module
public import problems.chouinard_graphical_balanced.lean.ObstructionBridge
public import problems.chouinard_graphical_balanced.lean.MixedBoundLinear
@[expose] public section

namespace Chouinard
open Finset
open Chouinard.Sharp

/-- The weighted finite obstruction, together with the asymptotic complement
bound, yields the exact least positive index of an unbounded family. -/
theorem least_index_from_certificate
    (certificate : ∀ q : ℕ, 3≤q → q≤8 → ∀ (x : Graph 16→ℝ),
        (∀ F, x F=0 ∨ x F=1) →
        (∀ p F, x (relabel p F)=x F) →
        (∀ F, IsMatching F → 2≤F.card → F.card+2≤q → x F=0) →
        (∀ H, H.card=q-1 → lowerWeight q x H=0 ∨ lowerWeight q x H=1) →
        ∀ F, 2≤F.card → F.card+2≤q → x F=0) :
    IsLeast {lam : ℕ | 0<lam ∧ UnboundedGraphicalDesigns lam} 9 := by
  refine ⟨⟨by decide,unbounded_nine⟩,?_⟩
  intro lam hlam
  rcases hlam with ⟨hp,hu⟩
  by_contra! hsmall
  obtain ⟨n,t,hn,ht,htN,D,hD⟩ := hu (max 16 (2*complementCapLinear lam))
  have hn16 : 16≤n := (Nat.le_max_left _ _).trans hn
  have hncap : 2*complementCapLinear lam≤n := (Nat.le_max_right _ _).trans hn
  exact finite_obstruction_from_certificate certificate hD ht htN hp hsmall hn16
    (eventual_complement_le_index_linear hD ht hp hncap)

end Chouinard
