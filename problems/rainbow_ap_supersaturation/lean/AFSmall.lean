module
public import problems.rainbow_ap_supersaturation.lean.AFDominantChain
public import problems.rainbow_ap_supersaturation.lean.AFDominantDouble
public import problems.rainbow_ap_supersaturation.lean.AFNonDominant
@[expose] public section

namespace RainbowAmplification.AF

private theorem dominant_small {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hl : l≤u)
    (hno : ¬ HasPair c l u B C) :
    ∃ D : Color, 6*((colPts c l u D).card:ℤ)≤u-l+5 := by
  classical
  by_cases hBB : HasPair c l u B B
  · by_cases hCC : HasPair c l u C C
    · exact (hno (doubles_force_pair hr h.2.2 hBB hCC)).elim
    · have H := dominant_double_small h hr hno hBB hCC
      exact ⟨C,by omega⟩
  · by_cases hCC : HasPair c l u C C
    · have H := dominant_double_small (triple_swap A B C h) hr
        (fun h=>hno (no_pair_symm.mp h)) hCC hBB
      exact ⟨B,by omega⟩
    · have hNA := no_adj_other h hno hBB hCC
      by_cases hgB : HasGapTwo c l u B
      · by_cases hgC : HasGapTwo c l u C
        · exact both_gaps_small h hr hNA hno hgB hgC
        · exact one_gap_packing h hr hNA hno hl hgB hgC
      · by_cases hgC : HasGapTwo c l u C
        · exact one_gap_packing (triple_swap A B C h) hr hNA
            (fun h=>hno (no_pair_symm.mp h)) hl hgC hgB
        · exact isolated_no_gaps h hr hNA hl hgB hgC

/-- Axenovich--Fon-Der-Flaass, Theorem 3: a rainbow-free coloring of an
integer interval has a color class of size at most (length+4)/6. -/
theorem rainbow_free_small_color {c : ℤ→Color} {l u : ℤ}
    (hr : RF c l u) (hl : l≤u) :
    ∃ D : Color, 6*((colPts c l u D).card:ℤ)≤u-l+5 := by
  classical
  by_cases hab : HasPair c l u 0 1
  · by_cases hac : HasPair c l u 0 2
    · by_cases hbc : HasPair c l u 1 2
      · exact non_dominant_small hr hl hab hac hbc
      · exact dominant_small (A:=0) (B:=1) (C:=2) (by unfold Triple; norm_num) hr hl hbc
    · exact dominant_small (A:=1) (B:=0) (C:=2) (by unfold Triple; norm_num) hr hl hac
  · exact dominant_small (A:=2) (B:=0) (C:=1) (by unfold Triple; norm_num) hr hl hab

end RainbowAmplification.AF
