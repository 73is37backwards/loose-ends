module

public import problems.erdos_0983.lean.Asymptotic
public import problems.erdos_0983.lean.PrimeMultiple
public import problems.erdos_0983.lean.phase.Combined
public import problems.erdos_0983.lean.growth.UnifiedAll
@[expose] public section

open Filter Real
open scoped Topology
namespace Erdos983Intermediate
open Param

/-- Sharp estimate in the polylogarithmic-excess regime of Erdős's open
intermediate-range question. The only analytic inputs not proved here are
the stated prime-harmonic estimate and fixed-parameter distinct-prime-factor
large-deviation/normal-order estimates. The prime number theorem is from Mathlib. -/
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
