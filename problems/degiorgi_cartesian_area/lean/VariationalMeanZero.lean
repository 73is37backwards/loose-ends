module

public import problems.degiorgi_cartesian_area.lean.VariationalEuler
public import problems.degiorgi_cartesian_area.lean.VariationalCompetitor

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-- A constant is a legitimate free-boundary Sobolev test. Classical IBP for
smooth maps is precisely the unchanged ordinary analytical input used here. -/
def SobolevField.const {n k : ℕ} (a : TargetPoint k) : SobolevField n k :=
  ⟨fun _ => a,fun _ => 0⟩

@[simp] theorem derivativeMat_const {n k : ℕ} (a : TargetPoint k) :
    derivativeMat (fun _ : DomainPoint n => a) = fun _ => 0 := by
  funext x
  ext p
  rcases p with ⟨i,j⟩
  simp [derivativeMat_apply]

theorem W1.const {n k : ℕ} (hIBP : ClassicalIBPInput n k)
    {c : DomainPoint n} {R : ℝ} (hR : 0 < R) (p : ℝ≥0∞) (a : TargetPoint k) :
    W1 c R p (SobolevField.const a) := by
  refine ⟨memLp_const a,memLp_const 0,?_⟩
  have hh := hIBP c R (fun _ => a) hR contDiff_const.contDiffOn
  simpa [SobolevField.const] using hh

/-- Constant-vector tests of the proved weak Euler equation imply actual
Bochner mean zero, the compatibility condition of the Neumann iteration. -/
theorem weakEuler_meanZero {n k : ℕ} (hIBP : ClassicalIBPInput n k)
    {c : DomainPoint n} {R : ℝ} (hR : 0<R)
    {D : AreaMat n k → AreaMat n k} {u : SobolevField n k}
    {h : DomainPoint n → TargetPoint k} (hInt : Integrable h (ballMeasure c R))
    (hE : WeakEuler c R D u h) :
    ∫ x, h x ∂ballMeasure c R = 0 := by
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ h hInt
  intro a
  have ha := hE (SobolevField.const a) (W1.const hIBP hR 2 a)
  simpa [SobolevField.const,real_inner_comm] using ha

#print axioms weakEuler_meanZero

end DeGiorgiCartesian
