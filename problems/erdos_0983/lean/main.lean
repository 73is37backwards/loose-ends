module

public import problems.erdos_0983.lean.Asymptotic
public import problems.erdos_0983.lean.PrimeMultiple
public import problems.erdos_0983.lean.phase.Combined
public import problems.erdos_0983.lean.growth.FullExact
public import problems.erdos_0983.lean.MertensBridge
@[expose] public section

open Filter Real
open scoped Topology
namespace Erdos983Intermediate
open Param

/-- Sharp estimate in the polylogarithmic-excess regime of Erdős's open
intermediate-range question. The only analytic inputs not proved here are
the prime-harmonic estimate (now discharged in the headline wrappers) and
fixed-parameter distinct-prime-factor large-deviation/normal-order estimates.
The prime number theorem is from Mathlib. -/
theorem erdos_983_intermediate (ld : PublishedLD) (mm : PublishedMertens)
    (k : ℕ→ℕ) (C : ℝ) (hC : 0<C)
    (hk : ∀ᶠ n in atTop, n.primeCounting < k n ∧ k n ≤ n)
    (hsmall : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hgrowth : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-C*L n) ≤ (excess n (k n):ℝ)) :
    Tendsto (fun n => (f (k n) n:ℝ)/L n-rateInverse (exponent n (k n))) atTop (𝓝 0) := by
  apply variable_shape_limit (fun n => exponent n (k n))
    (fun n => (f (k n) n:ℝ)/L n) C
  · filter_upwards [hk,hgrowth,L_tendsto.eventually_gt_atTop 0] with n hn hg hL
    have ht : (0:ℝ)<excess n (k n) := by exact_mod_cast excess_pos hn.1
    have htn : (excess n (k n):ℝ)≤n := by
      exact_mod_cast (show excess n (k n)≤n from (Nat.sub_le _ _).trans hn.2)
    exact exponent_interval ht htn hL hg
  · intro φ hφ α hα hconv
    have hN : Tendsto φ atTop atTop := hφ.tendsto_atTop
    exact fixed_exponent ld mm hC hα.1 hN
      (hN.eventually (hk.mono (fun n hn => hn.1)))
      (hsmall.comp hN) hconv (hN.eventually hgrowth)

end Erdos983Intermediate

open Filter Real
open scoped Topology
namespace Erdos983Intermediate
open Param

/-- In particular, every fixed multiplier of the prime count greater than one
has the same sharp asymptotic constant e. -/
theorem erdos_983_prime_multiple (ld : PublishedLD) (mm : PublishedMertens)
    (ell : ℝ) (hell : 1<ell) :
    Tendsto (fun n => (f (multipleK ell n) n:ℝ)/L n) atTop (𝓝 (exp 1)) := by
  have H := fixed_exponent (N := id) (k := multipleK ell) (C := 2) (α := 1)
    ld mm (by norm_num) (by norm_num) tendsto_id
    ((multipleK_eventually_range hell).mono (fun n hn => hn.1))
    (multipleK_density_zero hell)
    (multipleK_exponent_one hell)
    (multipleK_excess_window hell)
  simpa only [id_eq,rateInverse_one] using H

end Erdos983Intermediate

/-! The public headline results below discharge the Mertens premises using
the kernel-checked Erdős–Sárközy harmonic-prime estimate. Auxiliary statements
above and in the phase/growth modules retain their original modular interfaces. -/

namespace Erdos983Intermediate
open Filter Real
open scoped Topology
open Param

/-- Polylogarithmic excess, with only the prime-factor distribution premise. -/
theorem erdos_983_intermediate_proved (ld : PublishedLD)
    (k : ℕ→ℕ) (C : ℝ) (hC : 0<C)
    (hk : ∀ᶠ n in atTop, n.primeCounting < k n ∧ k n ≤ n)
    (hsmall : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hgrowth : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-C*L n) ≤ (excess n (k n):ℝ)) :
    Tendsto (fun n => (f (k n) n:ℝ)/L n-rateInverse (exponent n (k n))) atTop (𝓝 0) :=
  erdos_983_intermediate ld Param.publishedMertens_proved k C hC hk hsmall hgrowth

/-- Fixed multiples of the prime count, with only the prime-factor distribution premise. -/
theorem erdos_983_prime_multiple_proved (ld : PublishedLD)
    (ell : ℝ) (hell : 1<ell) :
    Tendsto (fun n => (f (multipleK ell n) n:ℝ)/L n) atTop (𝓝 (exp 1)) :=
  erdos_983_prime_multiple ld Param.publishedMertens_proved ell hell

end Erdos983Intermediate

namespace Erdos983Intermediate.Phase
open Filter Real
open scoped Topology

/-- Unconditional sharp estimate in the super-polylogarithmic window. -/
theorem erdos_983_superpolylog_proved (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop, n.primeCounting < k n ∧ k n≤n)
    (hSL : Tendsto (fun n => S k n/L n) atTop atTop)
    (hS2 : Tendsto (fun n => (S k n)^2/(log (S k n)*log n)) atTop (𝓝 0)) :
    Tendsto (fun n => (f (k n) n:ℝ) / F (S k n) (L n)) atTop (𝓝 1) :=
  erdos_983_superpolylog Param.publishedTwoSidedMertens_proved k hk hSL hS2

/-- Unconditional fixed-power phase transition. -/
theorem erdos_983_phase_power_proved (k : ℕ→ℕ)
    (A : ℝ) (hA : 1<A)
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n ∧ k n≤n)
    (hS : Tendsto (fun n => S k n/(L n)^A) atTop (𝓝 1)) :
    Tendsto (fun n => (f (k n) n:ℝ)*log (L n)/(L n)^A) atTop
      (𝓝 (max (1/(A-1)) (4/A))) :=
  erdos_983_phase_power Param.publishedTwoSidedMertens_proved k A hA hk hS

/-- Combined moving-shape estimate, retaining only the prime-factor distribution premise. -/
theorem erdos_983_combined_proved (ld : Param.PublishedLD) (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => S k n^2/(log (S k n)*log n)) atTop (𝓝 0)) :
    Tendsto (fun n => (f (k n) n:ℝ)/Param.combinedScale n (S k n)) atTop (𝓝 1) :=
  erdos_983_combined ld Param.publishedTwoSidedMertens_proved k hk hsmall hS2

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- Unconditional supercritical logarithmic exponent. -/
theorem erdos_983_supercritical_exact_proved (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop atTop) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/H (Phase.S k) n) atTop (𝓝 (1/4:ℝ)) :=
  erdos_983_supercritical_exact Param.publishedTwoSidedMertens_proved k hk hsmall hHL

/-- Unconditional critical logarithmic exponent. -/
theorem erdos_983_critical_exact_proved (k : ℕ→ℕ)
    {gamma:ℝ} (hg : 0<gamma)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop (𝓝 gamma)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/L n) atTop (𝓝 (max (1/2) (gamma/4))) :=
  erdos_983_critical_exact Param.publishedTwoSidedMertens_proved k hg hk hsmall hHL

/-- Unconditional logarithmic equivalent for divergent deficit ratios. -/
theorem erdos_983_unified_divergent_proved (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hSL:Tendsto (fun n=>Phase.S k n/L n) atTop atTop)
    (hSX:Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/logScale n (Phase.S k n)) atTop (𝓝 1) :=
  erdos_983_unified_divergent Param.publishedTwoSidedMertens_proved k hk hSL hSX

/-- Unified logarithmic equivalent, retaining only the prime-factor distribution premise. -/
theorem erdos_983_unified_logarithmic_proved (ld:Param.PublishedLD) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hSX:Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/logScaleAll n (Phase.S k n)) atTop (𝓝 1) :=
  erdos_983_unified_logarithmic ld Param.publishedTwoSidedMertens_proved k hk hsmall hSX

/-- Unconditional sharp high-polynomial exponent. -/
theorem erdos_983_polynomial_exact_proved
    (k:ℕ→ℕ) {a:ℝ} (ha:1/2<a) (ha1:a<1)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hta:Tendsto (fun n=>log ((k n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/X n) atTop (𝓝 (polyExponent a)) :=
  erdos_983_polynomial_exact Param.publishedTwoSidedMertens_proved k ha ha1 hk hta

/-- Unified polynomial logarithmic equivalent with only the prime-factor distribution premise. -/
theorem erdos_983_unified_polynomial_logarithmic_proved (ld:Param.PublishedLD) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    {b:ℝ} (hb:b<1/2)
    (hbound:∀ᶠ n in atTop,Phase.S k n/X n≤b) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/polyLogScale n (Phase.S k n)) atTop (𝓝 1) :=
  erdos_983_unified_polynomial_logarithmic ld Param.publishedTwoSidedMertens_proved k hk hsmall hb hbound

/-- Unconditional complete fixed-exponent asymptotics throughout the sparse range. -/
theorem erdos_983_full_fixed_exponent_proved : FullFixedExponent :=
  erdos_983_full_fixed_exponent Param.publishedTwoSidedMertens_proved

/-- Full oscillating logarithmic equivalent with only the prime-factor distribution premise. -/
theorem erdos_983_full_logarithmic_proved (ld:Param.PublishedLD) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/fullPolyLogScale n (Phase.S k n)) atTop (𝓝 1) :=
  erdos_983_full_logarithmic ld Param.publishedTwoSidedMertens_proved k hk hsmall

end Erdos983Intermediate.Growth
