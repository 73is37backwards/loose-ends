module
public import problems.chouinard_graphical_balanced.lean.Glue
public import problems.chouinard_graphical_balanced.lean.MatchingWeight
@[expose] public section

namespace Chouinard
open Finset
open Chouinard.Sharp

/-- Transferring the finite graph certificate back to an arbitrary design. -/
theorem finite_certificate_implies_no_design {n t q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t q D) (hq : t+q=n.choose 2)
    (hn : 16≤n) (hq3 : 3≤q) (hq8 : q≤8)
    (hm : ∀ F : Graph n, IsMatching F → 2≤F.card → F.card+2≤q → designWeight D F=0)
    (certificate : ∀ (x : Graph 16→ℝ),
        (∀ F, x F=0 ∨ x F=1) →
        (∀ p F, x (relabel p F)=x F) →
        (∀ F, IsMatching F → 2≤F.card → F.card+2≤q → x F=0) →
        (∀ H, H.card=q-1 → lowerWeight q x H=0 ∨ lowerWeight q x H=1) →
        ∀ F, 2≤F.card → F.card+2≤q → x F=0) : False := by
  let f := Fin.castLEEmb hn
  let x : Graph 16→ℝ := fun F => designWeight D (F.map (edgeEmb f))
  have hN : 120≤n.choose 2 := (show 120≤Nat.choose 16 2 by decide).trans (Nat.choose_le_choose 2 hn)
  have hU : 2*(q-1)<(univ : Graph n).card := by rw [card_univ,card_edge]; omega
  have hw : ∀ H : Graph n, H.card=q-1 → lowerWeight q (designWeight D) H=0 ∨ lowerWeight q (designWeight D) H=1 := by
    intro H hH
    exact lower_binary q hq3 univ hU (designWeight D)
      (fun H _ _ => weight_binary D H)
      (fun R _ hR => weight_row des hq hq3 R hR) H (subset_univ H) hH
  have hh : ∀ F : Graph 16, 2≤F.card → F.card+2≤q → x F=0 :=
    certificate x (fun F => weight_binary D _) (restrict_invariant f _ (weight_invariant des))
      (fun F hF h2 hq' => hm _ (matching_embedded f _ hF) (by simpa using h2) (by simpa using hq'))
      (restrict_lower_binary f _ hw)
  apply nontrivial_false_of_all_lower_zero des hq hn hq3 hq8
  exact all_lower_zero_of_small hn hq8 _ (weight_invariant des) hh

end Chouinard
