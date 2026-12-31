module
public import problems.erdos_0983.lean.growth.ForestWitness
public import problems.erdos_0983.lean.growth.PaddingAsymptotic
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

/-- Convert a sequence of uniformly bounded witnesses belonging to the
same varying integer sets into the literal exact-radius universal property. -/
theorem bounded_universal_eventual (hmert : Param.PublishedTwoSidedMertens)
    {k r : ℕ→ℕ} {a : ℝ} (ha : 0<a) (ha1 : a<1)
    (hr : Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 a))
    (hr0 : ∀ᶠ n in atTop,0<r n)
    (hk : ∀ᶠ n in atTop,n.primeCounting≤k n)
    (hBound : ∀ᶠ n in atTop,∀ A : Finset ℕ,A⊆Icc 1 n→A.card=k n→BoundedWitness A (r n)) :
    ∀ᶠ n in atTop, Universal (k n) n (r n) := by
  filter_upwards [exact_radius_eventual hmert ha ha1 hr hr0,hk,hBound] with n hp hkn hb
  intro A hA hAc
  obtain ⟨s,hs,hw⟩ := hb A hA hAc
  exact hp A hA (hAc.symm ▸ hkn) s hs hw

/-- Consequently the least universal witness radius respects the same bound. -/
theorem f_le_of_bounded_eventual (hmert : Param.PublishedTwoSidedMertens)
    {k r : ℕ→ℕ} {a : ℝ} (ha : 0<a) (ha1 : a<1)
    (hr : Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 a))
    (hr0 : ∀ᶠ n in atTop,0<r n)
    (hk : ∀ᶠ n in atTop,n.primeCounting≤k n)
    (hBound : ∀ᶠ n in atTop,∀ A : Finset ℕ,A⊆Icc 1 n→A.card=k n→BoundedWitness A (r n)) :
    ∀ᶠ n in atTop, f (k n) n≤r n := by
  filter_upwards [bounded_universal_eventual hmert ha ha1 hr hr0 hk hBound] with n hu
  exact f_le hu

#print axioms bounded_universal_eventual
#print axioms f_le_of_bounded_eventual
end Erdos983Intermediate.Growth
