module
public import problems.erdos_0983.lean.growth.MiddleExact
public import problems.erdos_0983.lean.growth.MiddleUpper
public import problems.erdos_0983.lean.growth.FullAll
public import problems.erdos_0983.lean.growth.WideExact
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem polyFullExponent_eq_middle {a:ℝ} (ha:a≤1/2) :
    polyFullExponent a=middleExponent a := by
  by_cases h:a≤1/3
  · rw [polyFullExponent_low h,middleExponent_plateau h]
  · by_cases h':a≤7/15
    · rw [polyFullExponent_middle (by linarith) h',middleExponent_stretch h',max_eq_left (by linarith)]
    · rw [polyFullExponent_three (by linarith) ha,middleExponent_tail (by linarith)]

/-- Complete fixed-exponent asymptotics throughout the sparse intermediate range. The
prime number theorem is internal; the upper bound uses the stated Mertens estimate. -/
theorem erdos_983_full_fixed_exponent (hmert:Param.PublishedTwoSidedMertens) : FullFixedExponent := by
  intro k a ha ha1 hk hta
  by_cases h:a≤1/2
  · rw [polyFullExponent_eq_middle h]
    apply middle_exact_of_open_upper h hk hta
    intro b hb hb1 j hj htj z hz
    rw [middleExponent_open hb] at hz
    exact middle_open_upper hmert hb hb1 j hj htj hz
  · rw [polyFullExponent_high (by linarith)]
    exact erdos_983_polynomial_exact hmert k (by linarith) ha1 hk hta

/-- Sharp relative logarithmic asymptotics for every sparse intermediate
sequence, with no regularity or convergence assumption on the excess. -/
theorem erdos_983_full_logarithmic (ld:Param.PublishedLD)
    (hmert:Param.PublishedTwoSidedMertens) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/fullPolyLogScale n (Phase.S k n)) atTop (𝓝 1) :=
  erdos_983_full_oscillating_from_fixed ld hmert (erdos_983_full_fixed_exponent hmert) k hk hsmall

#print axioms erdos_983_full_fixed_exponent
#print axioms erdos_983_full_logarithmic
end Erdos983Intermediate.Growth
