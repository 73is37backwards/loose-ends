module
public import problems.avkhadiev_hardy_problem8.lean.HardyActualEffectiveCounterexample
public import problems.avkhadiev_hardy_problem8.lean.HardySourceCrosswalk
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Complete answer to the literal universal yes/no question. The assertion
with every n≥3 and every real p≥1 is false. -/
theorem problem8_universal_false :
    ¬ ∀ (n : ℕ), 3≤n → ∀ (p : ℝ), 1≤p →
      ∀ Ω : Set (E n), IsOpen Ω → Ω.Nonempty → Ω≠univ → IsPathConnected Ω →
        HardySourceCrosswalk.sourceConstant Ω p ≤ (((n:ℝ)-2)/p)^p := by
  intro h
  obtain ⟨Ω,ho,hne,hproper,hconn,hcounter⟩ :=
    HardyActualEffectiveCounterexample.effective_counterexample
  let p : ℝ := 2^640
  have hp : (1:ℝ)≤p := one_le_pow₀ (by norm_num)
  have he := h 3 (by norm_num) p hp Ω ho hne hproper hconn
  have hl := (hcounter p (le_refl _)).2
  have h3 : ((3:ℕ):ℝ)-2=1 := by norm_num
  rw [h3] at he
  exact (not_le_of_gt hl) he

/-- Positive part: the claimed universal estimate holds in every dimension
at least four, for the full exponent range p≥1. -/
theorem problem8_dimensions_ge_four (n : ℕ) (hn : 4≤n) (p : ℝ) (hp : 1≤p)
    (Ω : Set (E n)) (ho : IsOpen Ω) (hne : Ω.Nonempty) (hproper : Ω≠univ) :
    HardySourceCrosswalk.sourceConstant Ω p ≤ (((n:ℝ)-2)/p)^p :=
  HardySourceCrosswalk.avkhadiev_source_form hn p hp Ω ho hne hproper

/-- There is a single nonempty proper path-connected open domain in
dimension three with the strict effective lower bound for all p ≥ 2^640. -/
theorem problem8_effective_counterexample :
    ∃ Ω : Set (E 3), IsOpen Ω ∧ Ω.Nonempty ∧ Ω ≠ univ ∧ IsPathConnected Ω ∧
      ∀ p : ℝ, (2:ℝ)^640 ≤ p →
        (1/(p*(1-(2:ℝ)^(-24:ℤ))))^p ≤ HardySourceCrosswalk.sourceConstant Ω p ∧
        (1/p)^p < HardySourceCrosswalk.sourceConstant Ω p :=
  HardyActualEffectiveCounterexample.effective_counterexample

end
#print axioms problem8_universal_false
#print axioms problem8_dimensions_ge_four
#print axioms problem8_effective_counterexample

end AvkhadievHardyProblem8
