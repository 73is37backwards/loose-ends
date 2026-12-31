module
public import problems.erdos_0983.lean.growth.PolyScalar
public import problems.erdos_0983.lean.growth.PolyLower
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem polyRate_tail_bound {a:ℝ} (ha:0≤a) {d:ℕ} (hd:3≤d) :
    polyRate a d≤1/((d:ℝ)-2) := by
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  unfold polyRate
  exact div_le_div_of_nonneg_right (by
    linarith [show 0≤1/(d:ℝ) by positivity]) (by linarith)

/-- At each adjacent integer pair the difference changes sign at the
explicit rational phase threshold. -/
theorem polyRate_adjacent_formula (a:ℝ) {d:ℕ} (hd:3≤d) :
    polyRate a d-polyRate a (d+1)=
      (1-a-(2*(d:ℝ)-1)/((d:ℝ)*((d:ℝ)+1)))/(((d:ℝ)-2)*((d:ℝ)-1)) := by
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  have h1 : (d:ℝ)≠0 := by linarith
  have h2 : (d:ℝ)-2≠0 := by linarith
  have h3 : (d:ℝ)+1≠0 := by linarith
  have h4 : (d:ℝ)-1≠0 := by linarith
  unfold polyRate
  push_cast
  rw [show (d:ℝ)+1-2=(d:ℝ)-1 by ring]
  field_simp [h1,h2,h3,h4]
  ring

#print axioms polyRate_adjacent_formula
end Erdos983Intermediate.Growth
