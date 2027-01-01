module
public import problems.chouinard_graphical_balanced.lean.FiniteImplies
public import problems.chouinard_graphical_balanced.lean.MatchingLower
public import problems.chouinard_graphical_balanced.lean.FourWeight
@[expose] public section

namespace Chouinard
open Finset
open Chouinard.Sharp

/-- Only the explicit finite certificate is left as a hypothesis here. -/
theorem finite_obstruction_from_certificate
    (certificate : ∀ q : ℕ, 3≤q → q≤8 → ∀ (x : Graph 16→ℝ),
        (∀ F, x F=0 ∨ x F=1) →
        (∀ p F, x (relabel p F)=x F) →
        (∀ F, IsMatching F → 2≤F.card → F.card+2≤q → x F=0) →
        (∀ H, H.card=q-1 → lowerWeight q x H=0 ∨ lowerWeight q x H=1) →
        ∀ F, 2≤F.card → F.card+2≤q → x F=0)
    {n t lam : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D)
    (_ht : 2≤t) (htN : t≤n.choose 2) (hlam : 0<lam) (hsmall : lam<9)
    (hn : 16≤n) (hql : n.choose 2-t≤lam) : False := by
  let q := n.choose 2-t
  have hq : t+q=n.choose 2 := by dsimp [q]; omega
  have hq8 : q≤8 := by dsimp [q]; omega
  have hnq : 2*q≤n := by omega
  rcases matching_row_cases des hq hnq hq8 hlam (by omega) with ⟨h3,heq⟩|⟨h4,h6⟩
  · subst lam
    exact finite_certificate_implies_no_design des hq hn h3 hq8
      (matching_lower_zero des hq hnq hq8) (certificate q h3 hq8)
  · subst lam
    have hq' : t+4=n.choose 2 := by omega
    have h2 : 2≤n.choose 2 := (show 2≤Nat.choose 16 2 by decide).trans (Nat.choose_le_choose 2 hn)
    exact full_weight_level_false des h2 (four_six_all_two des hq' (by omega))

end Chouinard
