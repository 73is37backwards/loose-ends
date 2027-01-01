module
public import problems.chouinard_graphical_balanced.lean.Restrict
public import problems.chouinard_graphical_balanced.lean.DesignWeight
public import problems.chouinard_graphical_balanced.lean.MatchingIso
public import problems.chouinard_graphical_balanced.lean.LeastIndex
@[expose] public section

namespace Chouinard
open Finset
open Chouinard.Sharp

/-- The embedding of vertices preserves disjointness of matching edges. -/
theorem matching_embedded {n m : ℕ} (f : Fin m ↪ Fin n) (G : Graph m)
    (hG : IsMatching G) : IsMatching (G.map (edgeEmb f)) := by
  intro e he a ha hne
  obtain ⟨e',he',rfl⟩ := mem_map.mp he
  obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
  have h := hG e' he' a' ha' (fun h => hne (congrArg (edgeEmb f) h))
  change Disjoint (e'.val.map f) (a'.val.map f)
  exact (Finset.disjoint_map f).mpr h

/-- Pull back a lower-weight zero result on 16 vertices to every graph with
at most six edges in an arbitrary sufficiently large graph. -/
theorem all_lower_zero_of_small {n q : ℕ} (hn : 16≤n) (hq8 : q≤8)
    (x : Graph n→ℝ) (hx : ∀ p G, x (relabel p G)=x G)
    (hzero : ∀ H : Graph 16, 2≤H.card → H.card+2≤q →
       x (H.map (edgeEmb (Fin.castLEEmb hn)))=0) :
    ∀ G : Graph n, 2≤G.card → G.card+2≤q → x G=0 := by
  intro G hG hGq
  obtain ⟨H,hH,he⟩ := transfer_small_value hn x hx G (by omega)
  rw [he]
  exact hzero H (by omega) (by omega)

/-- If every proper lower complement level is zero, the weighted row identity
forces the entire top complement level to be selected, contradicting nontriviality. -/
theorem nontrivial_false_of_all_lower_zero {n t q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t q D) (hq : t+q=n.choose 2)
    (hn : 16≤n) (hq3 : 3≤q) (hq8 : q≤8)
    (hzero : ∀ G : Graph n, 2≤G.card → G.card+2≤q → designWeight D G=0) : False := by
  have hN : 120≤n.choose 2 := (show 120≤Nat.choose 16 2 by decide).trans (Nat.choose_le_choose 2 hn)
  have hU : 2*(q-1)<(univ : Graph n).card := by rw [card_univ,card_edge]; omega
  have hh (H : Graph n) (hH : H.card=q-1) : designWeight D H=1 := by
    have h := weighted_determination q hq3 (univ : Graph n) hU (designWeight D) (q:ℝ)
      (fun R _ hR => weight_row des hq hq3 R hR) H (subset_univ H) hH
    have hW : lowerWeight q (designWeight D) H=0 := by
      unfold lowerWeight
      apply sum_eq_zero
      intro F hF
      obtain ⟨_,h2,hq'⟩ : F⊆H ∧ 2≤F.card ∧ F.card+2≤q := by simpa [lower] using hF
      rw [hzero F h2 hq',zero_div]
    rw [hW,sub_zero] at h
    have hne : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    simpa [div_self hne] using h
  have hex : q-1 ≤ (univ : Graph n).card := by rw [card_univ,card_edge]; omega
  obtain ⟨H,_,hH⟩ := exists_subset_card_eq hex
  have hHmem : Hᶜ∈D := by
    have h := hh H hH
    by_contra hn
    simp [designWeight,hn] at h
  obtain ⟨C,hC,hnot⟩ := des.incomplete Hᶜ hHmem
  have hCc : Cᶜ.card=q-1 := by
    rw [card_compl,hC,card_compl,card_edge,hH]
    omega
  have h := hh Cᶜ hCc
  simp [designWeight,hnot] at h


/-- A positive complement size with every graph selected is forbidden by
nontriviality. -/
theorem full_weight_level_false {n t lam r : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (hr : r≤n.choose 2)
    (hfull : ∀ F : Graph n, F.card=r → designWeight D F=1) : False := by
  have hr' : r ≤ (univ : Graph n).card := by simpa [card_edge] using hr
  obtain ⟨F,_,hF⟩ := exists_subset_card_eq hr'
  have hf : Fᶜ∈D := by
    have h := hfull F hF
    by_contra hn
    simp [designWeight,hn] at h
  obtain ⟨C,hC,hnot⟩ := des.incomplete Fᶜ hf
  have hc : Cᶜ.card=r := by
    rw [card_compl,hC,card_compl,card_edge,hF]
    omega
  have h := hfull Cᶜ hc
  simp [designWeight,hnot] at h

end Chouinard
