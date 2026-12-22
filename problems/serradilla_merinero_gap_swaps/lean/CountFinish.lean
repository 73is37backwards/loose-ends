module

public import problems.serradilla_merinero_gap_swaps.lean.SerradillaUpper
public import problems.serradilla_merinero_gap_swaps.lean.Lower

@[expose] public section
open scoped BigOperators
namespace SerradillaMerinero

def NaturalDomain (G : Finset ℕ) (g k : ℕ) : Prop :=
  ∃ m, 0<m ∧ m≤g-k+1 ∧ m∉G

noncomputable def allFailures (g k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (upperMenu g k).filter (fun G => ∃ F, GapSet G g F ∧ TypeA G k)

noncomputable def domainFailures (g k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (allFailures g k).filter (fun G => NaturalDomain G g k)

theorem mem_allFailures {g k : ℕ} {G : Finset ℕ} :
    G∈allFailures g k ↔ ∃ F,GapSet G g F ∧ TypeA G k := by
  classical
  unfold allFailures
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · rintro ⟨F,hF,hA⟩
    exact ⟨upperMenu_mem hF hA,⟨F,hF,hA⟩⟩

theorem mem_domainFailures {g k : ℕ} {G : Finset ℕ} :
    G∈domainFailures g k ↔ (∃ F,GapSet G g F ∧ TypeA G k) ∧ NaturalDomain G g k := by
  classical
  unfold domainFailures
  rw [Finset.mem_filter,mem_allFailures]

/-- Exact counting sandwich with an explicit positive coefficient and all finite
    gap-set conditions, in terms of h=g-k+2 and d=k-3. -/
theorem count_sandwich (h d : ℕ) (hh : 40*(d+1)≤h) :
    (h : ℝ)^(d+1)/(8*20^d*d.factorial) ≤
      ((domainFailures (h+d+1) (d+3)).card : ℝ) ∧
    (domainFailures (h+d+1) (d+3)).card≤(allFailures (h+d+1) (d+3)).card ∧
    (allFailures (h+d+1) (d+3)).card≤2^(d+2)*(d+2)^2*(h+d+1)^(d+1) := by
  classical
  have hsub : SerradillaLower.family h d ⊆ domainFailures (h+d+1) (d+3) := by
    intro G hG
    obtain ⟨hz,hadd,hcard,hhG,hF,hhigh,hmax,hm⟩ := SerradillaLower.family_good G hG
    apply mem_domainFailures.mpr
    refine ⟨⟨2*h,⟨hcard,hF,?_,hadd⟩,⟨h,hhG,?_,hF⟩⟩,?_⟩
    · intro x hx
      exact ⟨Nat.pos_of_ne_zero (fun e => hz (e ▸ hx)),hmax x hx⟩
    · simpa only [show d+3-1=d+2 by omega] using hhigh
    · obtain ⟨m,hmpos,hmlt,hmG,_⟩ := hm
      exact ⟨m,hmpos,by omega,hmG⟩
  have hcard := Finset.card_le_card hsub
  have hcast : ((SerradillaLower.family h d).card : ℝ) ≤
      ((domainFailures (h+d+1) (d+3)).card : ℝ) := by exact_mod_cast hcard
  refine ⟨le_trans (SerradillaLower.family_growth h d hh) hcast,?_ ,?_⟩
  · apply Finset.card_le_card
    exact Finset.filter_subset _ _
  · have H := upperMenu_card (h+d+1) (d+3) (by omega) (by omega)
    simp only [show d+3-1=d+2 by omega, show d+3-2=d+1 by omega] at H
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) H

end SerradillaMerinero
