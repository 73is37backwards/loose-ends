module
public import problems.erdos_0983.lean.growth.WideUpper
public import problems.erdos_0983.lean.growth.WideLimit
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- Sharp polynomial exponent for 1/2 < a < 1 and arbitrary subpower
fluctuations of the excess above the prime count. -/
theorem erdos_983_polynomial_exact (hmert:Param.PublishedTwoSidedMertens)
    (k:ℕ→ℕ) {a:ℝ} (ha:1/2<a) (ha1:a<1)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hta:Tendsto (fun n=>log ((k n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/X n) atTop (𝓝 (polyExponent a)) := by
  let t := fun n=>k n-n.primeCounting
  have ht0 : ∀ᶠ n in atTop,0<t n := hk.mono (fun n hn=>Nat.sub_pos_of_lt hn.1)
  have H := wide_limit_of_upper ha ha1 ht0 hta
    (fun b hb=>wide_upper_eventual hmert ha ha1 ht0 hta hb)
  apply H.congr'
  filter_upwards [hk] with n hn
  rw [show n.primeCounting+t n=k n by dsimp [t]; omega]

#print axioms erdos_983_polynomial_exact
end Erdos983Intermediate.Growth
