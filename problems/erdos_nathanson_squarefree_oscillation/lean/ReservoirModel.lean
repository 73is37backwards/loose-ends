module
public import problems.erdos_nathanson_squarefree_oscillation.lean.ReservoirOverlap
public import problems.erdos_nathanson_squarefree_oscillation.lean.ReservoirProbability
@[expose] public section
open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace SquarefreeOscillation

/-- Source inputs only; all statements here are unrestricted, so the variable E (the host)
    does not occur. See ET (1990), selector p.248, Theorem 2 and Lemma 11 p.255;
    Erdős–Nathanson–Tetali (1995), Lemmas 2 and 5(ii), pp.252–257.
    The parameter D=C^h is a reparametrization of the multiplier in ET. -/
def PublishedETModel (h : ℕ) : Prop :=
  ∃ Dstar : ℝ, ∀ D ≥ Dstar, ∃ Z : ℕ, ∃ P : Measure Outcomes,
    IsProbabilityMeasure P ∧ (∀ x, 0 ≤ etProb h D Z x ∧ etProb h D Z x ≤ 1) ∧
    CylinderLaw (etProb h D Z) P ∧
    (∀ᶠ n : ℕ in atTop, pairMass (etProb h D Z) (reps h Set.univ n) ≤ 1) ∧
    (∀ᵐ w ∂P, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ((reps h (sampleSet w) n).card : ℝ) ≤ K * Real.log (n : ℝ)) ∧
    (∀ᵐ w ∂P, ∃ c : ℕ, ∀ n a, (incident h (sampleSet w) n a).card ≤ c) ∧
    (∀ᵐ w ∂P, DisjointOverlapBound h (sampleSet w))

theorem global_upper_of_eventual {u : ℕ → ℕ} (H : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ K*Real.log (n : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, (u n : ℝ) ≤ B*(1+Real.log ((n:ℝ)+1)) := by
  obtain ⟨K,hK,hev⟩ := H
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  let M := (Finset.range (N+1)).sup u
  refine ⟨K+M, by positivity, ?_⟩
  intro n
  have lg : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hM : 0 ≤ (M:ℝ) := by positivity
  by_cases hn : N ≤ n
  · have l1 : Real.log (n:ℝ) ≤ 1+Real.log ((n:ℝ)+1) := by
      by_cases hn0 : n=0
      · simp [hn0]
      · have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        linarith [Real.log_le_log hp (show (n:ℝ)≤n+1 by linarith)]
    exact (hN n hn).trans ((mul_le_mul_of_nonneg_left l1 hK.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  · have H' : u n ≤ M := Finset.le_sup (f:=u) (Finset.mem_range.mpr (by omega))
    have HR : (u n : ℝ) ≤ M := by exact_mod_cast H'
    nlinarith [mul_nonneg hK.le lg, mul_nonneg hM lg]

theorem restricted_sample_exists {h : ℕ} (hh : 2 ≤ h) {E : Set ℕ} (rich : BalancedRich h E)
    (J : JansonHalf) (ET : PublishedETModel h) :
    ∃ X : Set ℕ, X ⊆ E ∧
      (∀ K : ℕ, ∃ N, ∀ n ≥ N, K ≤ (reps h X n).card) ∧
      (∃ c : ℕ, ∀ n a, (incident h X n a).card ≤ c) ∧
      (∃ d : ℕ, ∀ m n, m ≠ n → ((support h X m) ∩ (support h X n)).card ≤ d) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
          ((reps h X n).card : ℝ) ≤ B*(1+Real.log ((n:ℝ)+1))) := by
  classical
  obtain ⟨D₀,-,hmu⟩ := host_mean_lower (by omega : 1≤h) rich
  obtain ⟨Dstar,hmodel⟩ := ET
  let D := max D₀ Dstar
  obtain ⟨Z,P,hP,hp,law,hdelta,hu,hi,hb⟩ := hmodel D (le_max_right ..)
  let _ : IsProbabilityMeasure P := hP
  have hr := host_abundance_ae J h E _ P hp law (hmu D (le_max_left ..) Z) hdelta
  obtain ⟨w,hw,up,inc,pack⟩ := (hr.and (hu.and (hi.and hb))).exists
  let X := E ∩ sampleSet w
  have hsub : X ⊆ sampleSet w := Set.inter_subset_right
  obtain ⟨c,hc⟩ := inc
  obtain ⟨d,hd⟩ := commonSupport_of_disjointOverlap ⟨c,hc⟩ pack
  obtain ⟨B,hB,hupper⟩ := global_upper_of_eventual up
  refine ⟨X,Set.inter_subset_left, hw, ⟨c,fun n a => ?_⟩, ⟨d,fun m n hmn => ?_⟩,
    B,hB,fun n => ?_⟩
  · exact (Finset.card_le_card (reservoir_incident_mono hsub)).trans (hc n a)
  · exact (Finset.card_le_card (Finset.inter_subset_inter (reservoir_support_mono hsub)
      (reservoir_support_mono hsub))).trans (hd m n hmn)
  · have H : ((reps h X n).card : ℝ) ≤ (reps h (sampleSet w) n).card := by
      exact_mod_cast Finset.card_le_card (reservoir_reps_mono hsub)
    exact H.trans (hupper n)
end SquarefreeOscillation
