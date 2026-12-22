module

public import problems.croot_fourier_restriction.lean.MainCore
public import problems.croot_fourier_restriction.lean.ScoreWiener

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootRestriction
noncomputable section

/-- Counterexample for every integer modulus above an explicit threshold. -/
theorem counterexample
    {p : ℕ} (hp : 2^(2^20:ℕ)≤p) :
    ∃ f g h : Fin p→ℝ,
      (∀ x, (f x=0 ∨ f x=1) ∧ (g x=0 ∨ g x=1) ∧ (h x=0 ∨ h x=1) ∧ h x≤f x) ∧
      (∑ x,f x)=(∑ x,g x) ∧ (∑ x,f x)>(p:ℝ)/Real.log p ∧
      2*(∑ x,h x)=(∑ x,f x) ∧
      (∀ a, ‖realFourier p f a-realFourier p g a‖ <
        (p:ℝ)*Real.exp (-Real.sqrt (Real.log p))) ∧
      ∀ h0 : Fin p→ℝ, (∀ x,0≤h0 x ∧ h0 x≤g x) →
        ∃ a : Fin p, a.val≠0 ∧ ‖realFourier p h a-realFourier p h0 a‖ >
          (p:ℝ)/(Real.log p)^5 :=
  counterexample_of_score_wiener score_wiener hp

#print axioms counterexample
end
end CrootRestriction

