module
public import problems.chouinard_graphical_balanced.lean.DesignWeight
public import problems.chouinard_graphical_balanced.lean.MatchingIso
public import problems.chouinard_graphical_balanced.lean.Descent
@[expose] public section
namespace Chouinard
open Finset

theorem choose_small_lower_strict {q r : ℕ} (_hq:q≤8) (hr:2≤r) (hrq:r+2≤q) : q<q.choose r := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  rw [Nat.choose_succ_succ]
  have h₁ := choose_interior_ge (n:=a) (d:=b) (by omega) (by omega)
  have h₂ := choose_interior_ge (n:=a) (d:=b.succ) (by omega) (by omega)
  omega

theorem matching_lower_zero {n t q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t q D) (hq:t+q=n.choose 2) (hn:2*q≤n) (hq8:q≤8)
    (F : Graph n) (hm:IsMatching F) (hr:2≤F.card) (hrq:F.card+2≤q) : designWeight D F=0 := by
  rcases weight_binary D F with hz|ho
  · exact hz
  let R := canonicalMatching hn
  have hR : R.card=q := canonicalMatching_card hn
  have hRm : IsMatching R := canonicalMatching_isMatching hn
  have hconst : ∀ G∈R.powersetCard F.card, designWeight D G=1 := by
    intro G hG
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hG
    have hg : IsMatching G := fun a ha b hb hn => hRm a (hsub ha) b (hsub hb) hn
    rw [matching_value_invariant hg hm hc _ (weight_invariant des),ho]
  have hs : R.powersetCard F.card ⊆ R.powerset := fun G hg => mem_powerset.mpr (mem_powersetCard.mp hg).1
  have hl := sum_le_sum_of_subset_of_nonneg (f:=designWeight D) hs (fun G _ _=>by
    rcases weight_binary D G with h|h
    · rw [h]
    · rw [h]; norm_num)
  rw [sum_congr rfl hconst,sum_const,card_powersetCard,hR,weight_incidence des hq R hR] at hl
  simp at hl
  have hh : q.choose F.card≤q := by exact_mod_cast hl
  exact False.elim ((Nat.not_lt_of_ge hh) (choose_small_lower_strict hq8 hr hrq))

end Chouinard
