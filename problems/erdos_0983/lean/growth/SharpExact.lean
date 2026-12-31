module
public import problems.erdos_0983.lean.growth.SharpEngine
public import problems.erdos_0983.lean.growth.SharpHeadlineFromEngine
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- Exact supercritical logarithmic exponent. -/
theorem erdos_983_supercritical_exact (hmert : Param.PublishedTwoSidedMertens) (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop atTop) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/H (Phase.S k) n) atTop (𝓝 (1/4:ℝ)) :=
  sharp_supercritical_limit_of_engine verifiedSharpUpperEngine hmert k hk hsmall hHL

/-- Exact critical logarithmic exponent for every positive gamma. -/
theorem erdos_983_critical_exact (hmert : Param.PublishedTwoSidedMertens) (k : ℕ→ℕ)
    {gamma:ℝ} (hg : 0<gamma)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop (𝓝 gamma)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/L n) atTop (𝓝 (max (1/2) (gamma/4))) :=
  sharp_critical_limit_of_engine verifiedSharpUpperEngine hmert k hg hk hsmall hHL

#print axioms erdos_983_supercritical_exact
#print axioms erdos_983_critical_exact
end Erdos983Intermediate.Growth
