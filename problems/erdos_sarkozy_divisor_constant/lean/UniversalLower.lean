module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerAsymptotic
public import problems.erdos_sarkozy_divisor_constant.lean.PositivePublished
public import problems.erdos_sarkozy_divisor_constant.lean.SparsePublished
@[expose] public section
namespace ErdosSarkozySharp
open Filter Real
open scoped Topology

/-- Sharp universal lower coefficient in the generalized-divisor asymptotic. -/
theorem erdos_sarkozy_lower (hm:PublishedMertens) {a:ℝ} (ha:IsRoot a)
    (A:Set ℕ) (hA:Tendsto (H A) atTop atTop) {b:ℝ} (hb:b<sharpConstant a) :
    ∃ᶠ n in atTop,b<score A n := by
  apply universal_lower_from_gates ha A hA (positive_published_gate hm ha A) _ hb
  refine ⟨(1-a/2)/16,by linarith [ha.2.1],?_⟩
  exact sparse_gate_published hA hm (show 0<a/2 by linarith [ha.1]) (show a/2<1 by linarith [ha.2.1])

#print axioms erdos_sarkozy_lower
end ErdosSarkozySharp
