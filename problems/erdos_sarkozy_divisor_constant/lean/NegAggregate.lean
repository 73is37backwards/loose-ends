module
public import problems.erdos_sarkozy_divisor_constant.lean.NegLocalMass
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

theorem neg_band_unique {X B a j k:ℕ} {C:ℝ}
    (hj:NegBand X C B j a) (hk:NegBand X C B k a) : j=k := by
  have h1:∀ {i l:ℕ},i<l→NegBand X C B i a→NegBand X C B l a→False:=by
    intro i l hil hi hl
    have H:negS (i+1)≤negS l:=negS_mono (by omega)
    have he:negS (i+1)=2*negS i:=by unfold negS; rw [pow_succ]; ring
    rw [he] at H
    exact (not_lt_of_ge (H.trans hl.2.2.1)) hi.2.2.2.1
  rcases lt_trichotomy j k with H|H|H
  · exact (h1 H hj hk).elim
  · exact H
  · exact (h1 H hk hj).elim

theorem neg_family_biUnion {X B:ℕ} {C:ℝ} (J:Finset ℕ) :
    negFamily X C B J=J.biUnion (fun j=>negFamily X C B {j}) := by
  ext a
  simp [negFamily, and_left_comm, and_assoc, exists_and_left]
  tauto

theorem neg_family_harmonic_sum {X B:ℕ} {C:ℝ} (J:Finset ℕ) :
    H (↑(negFamily X C B J):Set ℕ) X=
      ∑j∈J,∑a∈negFamily X C B {j},(1:ℝ)/(a:ℝ) := by
  classical
  have hdis : Set.PairwiseDisjoint (↑J:Set ℕ) (fun j=>negFamily X C B {j}) := by
    intro j hj k hk hjk
    change Disjoint (negFamily X C B {j}) (negFamily X C B {k})
    rw [Finset.disjoint_left]
    intro a ha hb
    have ha':NegBand X C B j a:=by simpa [negFamily] using (mem_filter.mp ha).2
    have hb':NegBand X C B k a:=by simpa [negFamily] using (mem_filter.mp hb).2
    exact hjk (neg_band_unique ha' hb')
  unfold H
  calc
    _ = ∑ a∈negFamily X C B J,(1:ℝ)/(a:ℝ) := by
      apply sum_congr _ (fun _ _=>rfl)
      ext a
      simp [negFamily]
    _ = _ := by rw [neg_family_biUnion J,sum_biUnion hdis]

theorem neg_family_mass_lower {X B:ℕ} {C h:ℝ} (J:Finset ℕ)
    (hband:∀j∈J,h≤∑a∈negFamily X C B {j},(1:ℝ)/(a:ℝ)) :
    (J.card:ℝ)*h≤H (↑(negFamily X C B J):Set ℕ) X:=by
  rw [neg_family_harmonic_sum J]
  calc
    _ = ∑j∈J,h := by simp
    _ ≤ _ := sum_le_sum hband
#print axioms neg_family_mass_lower
end ErdosSarkozySharp
