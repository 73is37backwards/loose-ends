module

public import problems.freiman_restricted_deficit.lean.CeilLog
public import problems.freiman_restricted_deficit.lean.PopularTie

@[expose] public section


namespace FreimanRestricted
open Finset

def feasibleDifferences (n m : ℕ) : Set ℕ :=
  {k | ∃ (A : Finset ℤ) (G : Finset (ℤ×ℤ)), G⊆A×ˢA ∧ A.card=n ∧
      (sumSet G).card=m ∧ (diffSet G).card=k}

lemma feasibleDifferences_bound {n m k : ℕ} (hk : k∈feasibleDifferences n m) : k≤n*m := by
  obtain ⟨A,G,hG,hA,hS,hD⟩:=hk
  rw [←hD,←hA,←hS]
  exact (card_le_card (diffSet_subset_fullDiff hG)).trans (fullDiff_card_le _ _)

/-- The actual finite extremal value exists and its deficit is bounded
from both sides with the sharp fixed-m exponent. -/
theorem freiman_optimum_clog (n m : ℕ) (hm : 2≤m) (hn : 2^(Nat.clog 2 m)≤n) :
    let d:=Nat.clog 2 m
    ∃ K : ℕ, IsGreatest (feasibleDifferences n m) K ∧
      (n:ℝ)^(1-1/(d:ℝ))/(32*(m:ℝ)^2) < (n:ℝ)*(m:ℝ)-(K:ℝ) ∧
      (n:ℝ)*(m:ℝ)-(K:ℝ) ≤
        (m:ℝ)*(d:ℝ)*((2:ℝ)^(d-1)+1)*(n:ℝ)^(1-1/(d:ℝ)) := by
  classical
  dsimp only
  obtain ⟨hu,hl⟩:=freiman_sharp_deficit_clog n m hm hn
  obtain ⟨A,G,hG,hA,hS,hdef⟩:=hl
  let F:= (range (n*m+1)).filter (fun k => k∈feasibleDifferences n m)
  have hf (k : ℕ) : k∈F ↔ k∈feasibleDifferences n m := by
    constructor
    · intro h; exact (mem_filter.mp h).2
    · intro h
      have H:=feasibleDifferences_bound h
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have hw : (diffSet G).card∈feasibleDifferences n m := ⟨A,G,hG,hA,hS,rfl⟩
  have hF : F.Nonempty := ⟨_,(hf _).2 hw⟩
  let K := F.max' hF
  have hK : IsGreatest (feasibleDifferences n m) K := by
    refine ⟨(hf K).1 (max'_mem F hF),?_⟩
    intro k hk
    exact le_max' F _ ((hf k).2 hk)
  refine ⟨K,hK,?_,?_⟩
  · obtain ⟨B,H,hH,hB,hT,hK'⟩:=hK.1
    have H' := hu B H hH hB hT
    simpa [hK'] using H'
  · have H := hK.2 hw
    have H' : ((diffSet G).card:ℝ)≤(K:ℝ) := by exact_mod_cast H
    exact (sub_le_sub_left H' _).trans (by simpa [mul_comm] using hdef)

#print axioms feasibleDifferences_bound
#print axioms freiman_optimum_clog
end FreimanRestricted
