module
public import problems.chouinard_graphical_balanced.lean.CertificateBridge
public import problems.chouinard_graphical_balanced.lean.ArithmeticAll
public import problems.chouinard_graphical_balanced.lean.ConcreteProofAggregates
public import problems.chouinard_graphical_balanced.lean.ConcreteRowCoverageAll
public import problems.chouinard_graphical_balanced.lean.ConcreteReps
@[expose] public section

namespace Chouinard
open Finset
open Chouinard.Sharp

/-- All sparse rows and representative coverage are kernel checked.
This discharges the finite small-index obstruction with no arithmetic or
graph-isomorphism oracle. -/
theorem finite_certificate (q : ℕ) (hq3 : 3≤q) (hq8 : q≤8)
    (x : Graph 16→ℝ) (hx : ∀ F, x F=0 ∨ x F=1)
    (hinv : ∀ p F, x (relabel p F)=x F)
    (hm : ∀ F, IsMatching F → 2≤F.card → F.card+2≤q → x F=0)
    (hw : ∀ H, H.card=q-1 → lowerWeight q x H=0 ∨ lowerWeight q x H=1)
    (G : Graph 16) (hG2 : 2≤G.card) (hGq : G.card+2≤q) : x G=0 := by
  interval_cases q
  · omega
  · refine certificate_of_trace 4 2 zerosQ4Step0 traceQ4 (by decide) ?_ ?_ traceQ4_coverage_checked traceQ4_entries_checked traceQ4_all_zero all_reps_complete x hx hinv hm hw G hG2 hGq
    · intro r hr hrq
      exact cert_scale_Dvd _ _ (by decide) (by decide) hr hrq
    · intro k hk
      change k ∈ ([(2, 0)] : List Key).toFinset at hk
      simp only [List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false] at hk
      subst k
      exact ⟨rep_matching_2.1,by change 2≤(repGraph 2 0).card; rw [rep_matching_2.2],by change (repGraph 2 0).card+2≤4; rw [rep_matching_2.2]⟩
  · refine certificate_of_trace 5 6 zerosQ5Step0 traceQ5 (by decide) ?_ ?_ traceQ5_coverage_checked traceQ5_entries_checked traceQ5_all_zero all_reps_complete x hx hinv hm hw G hG2 hGq
    · intro r hr hrq
      exact cert_scale_Dvd _ _ (by decide) (by decide) hr hrq
    · intro k hk
      change k ∈ ([(2, 0), (3, 1)] : List Key).toFinset at hk
      simp only [List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false] at hk
      rcases hk with rfl | rfl
      · exact ⟨rep_matching_2.1,by change 2≤(repGraph 2 0).card; rw [rep_matching_2.2],by change (repGraph 2 0).card+2≤5; rw [rep_matching_2.2]; decide⟩
      · exact ⟨rep_matching_3.1,by change 2≤(repGraph 3 1).card; rw [rep_matching_3.2]; decide,by change (repGraph 3 1).card+2≤5; rw [rep_matching_3.2]⟩
  · refine certificate_of_trace 6 12 zerosQ6Step0 traceQ6 (by decide) ?_ ?_ traceQ6_coverage_checked traceQ6_entries_checked traceQ6_all_zero all_reps_complete x hx hinv hm hw G hG2 hGq
    · intro r hr hrq
      exact cert_scale_Dvd _ _ (by decide) (by decide) hr hrq
    · intro k hk
      change k ∈ ([(2, 0), (3, 1), (4, 2)] : List Key).toFinset at hk
      simp only [List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact ⟨rep_matching_2.1,by change 2≤(repGraph 2 0).card; rw [rep_matching_2.2],by change (repGraph 2 0).card+2≤6; rw [rep_matching_2.2]; decide⟩
      · exact ⟨rep_matching_3.1,by change 2≤(repGraph 3 1).card; rw [rep_matching_3.2]; decide,by change (repGraph 3 1).card+2≤6; rw [rep_matching_3.2]; decide⟩
      · exact ⟨rep_matching_4.1,by change 2≤(repGraph 4 2).card; rw [rep_matching_4.2]; decide,by change (repGraph 4 2).card+2≤6; rw [rep_matching_4.2]⟩
  · refine certificate_of_trace 7 60 zerosQ7Step0 traceQ7 (by decide) ?_ ?_ traceQ7_coverage_checked traceQ7_entries_checked traceQ7_all_zero all_reps_complete x hx hinv hm hw G hG2 hGq
    · intro r hr hrq
      exact cert_scale_Dvd _ _ (by decide) (by decide) hr hrq
    · intro k hk
      change k ∈ ([(2, 0), (3, 1), (4, 2), (5, 5)] : List Key).toFinset at hk
      simp only [List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact ⟨rep_matching_2.1,by change 2≤(repGraph 2 0).card; rw [rep_matching_2.2],by change (repGraph 2 0).card+2≤7; rw [rep_matching_2.2]; decide⟩
      · exact ⟨rep_matching_3.1,by change 2≤(repGraph 3 1).card; rw [rep_matching_3.2]; decide,by change (repGraph 3 1).card+2≤7; rw [rep_matching_3.2]; decide⟩
      · exact ⟨rep_matching_4.1,by change 2≤(repGraph 4 2).card; rw [rep_matching_4.2]; decide,by change (repGraph 4 2).card+2≤7; rw [rep_matching_4.2]; decide⟩
      · exact ⟨rep_matching_5.1,by change 2≤(repGraph 5 5).card; rw [rep_matching_5.2]; decide,by change (repGraph 5 5).card+2≤7; rw [rep_matching_5.2]⟩
  · refine certificate_of_trace 8 60 zerosQ8Step0 traceQ8 (by decide) ?_ ?_ traceQ8_coverage_checked traceQ8_entries_checked traceQ8_all_zero all_reps_complete x hx hinv hm hw G hG2 hGq
    · intro r hr hrq
      exact cert_scale_Dvd _ _ (by decide) (by decide) hr hrq
    · intro k hk
      change k ∈ ([(2, 0), (3, 1), (4, 2), (5, 5), (6, 14)] : List Key).toFinset at hk
      simp only [List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rep_matching_2.1,by change 2≤(repGraph 2 0).card; rw [rep_matching_2.2],by change (repGraph 2 0).card+2≤8; rw [rep_matching_2.2]; decide⟩
      · exact ⟨rep_matching_3.1,by change 2≤(repGraph 3 1).card; rw [rep_matching_3.2]; decide,by change (repGraph 3 1).card+2≤8; rw [rep_matching_3.2]; decide⟩
      · exact ⟨rep_matching_4.1,by change 2≤(repGraph 4 2).card; rw [rep_matching_4.2]; decide,by change (repGraph 4 2).card+2≤8; rw [rep_matching_4.2]; decide⟩
      · exact ⟨rep_matching_5.1,by change 2≤(repGraph 5 5).card; rw [rep_matching_5.2]; decide,by change (repGraph 5 5).card+2≤8; rw [rep_matching_5.2]; decide⟩
      · exact ⟨rep_matching_6.1,by change 2≤(repGraph 6 14).card; rw [rep_matching_6.2]; decide,by change (repGraph 6 14).card+2≤8; rw [rep_matching_6.2]⟩

end Chouinard
