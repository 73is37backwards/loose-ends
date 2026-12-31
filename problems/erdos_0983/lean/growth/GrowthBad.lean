module
public import problems.erdos_0983.lean.phase.Bad
public import problems.erdos_0983.lean.phase.Combined
@[expose] public section

open Filter Real Finset
open scoped Topology BigOperators

namespace Erdos983Intermediate

/-- At fixed n, increasing k (above the prime count) cannot increase f. -/
theorem f_antitone_above_primes {k l n : ℕ}
    (hk : n.primeCounting < k) (hkl : k ≤ l) : f l n ≤ f k n := by
  apply f_le
  intro A hA hcard
  obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq (show k≤A.card by omega)
  obtain ⟨E,hEc,hEp,hcover⟩ := f_attains hk B (hBA.trans hA) hB
  refine ⟨E,hEc,hEp,hcover.trans_le (Finset.card_le_card ?_)⟩
  intro a ha
  exact Finset.mem_filter.mpr ⟨hBA (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩

namespace Phase

/-- A high total number of distinct prime factors is exceptional on the excess scale. -/
theorem highBad_eventual {S : ℕ→ℝ} {t u : ℕ→ℕ} (ε : ℝ)
    (he : 0<ε) (he' : ε<1)
    (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hu : ∀ᶠ n in atTop, (1+ε/2)*R (S n) (L n) ≤ ((u n+1:ℕ):ℝ))
    (hm : PublishedMertensUpper)
    (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-S n)≤t n)
    (hsmall : Tendsto (fun n => S n/log n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (highBad n (u n)).card≤t n/8 := by
  have H := high_moment_normalized ε he he' hS hSL hu hm
  have H' := high_penalty ε 0 he he' hS hSL hu
  filter_upwards [H.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    H',ht,(excess_tendsto ht hsmall).eventually_ge_atTop 16] with n hH hz htn ht8
  have hh := normalized_count_le (z:=zHigh ε S n) (k:=u n+1)
    (show 0<zHigh ε S n by linarith [hz.1]) (Nat.cast_nonneg _) htn
    (highBad_moment n (u n) hz.1) hH.le
  have hh' : 16*(highBad n (u n)).card ≤ t n := by
    exact_mod_cast (show 16*((highBad n (u n)).card:ℝ) ≤ t n by linarith)
  omega

/-- The harmonic lower bound remains valid at the critical and larger scales
whenever the requested number of factors lies in the existing attachment range. -/
theorem growth_omega_lower {S : ℕ→ℝ} {k m : ℕ→ℕ}
    (ε : ℝ) (he : 0<ε) (he' : ε<1)
    (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hm2 : ∀ᶠ n in atTop, 2≤m n)
    (hmUpper : ∀ᶠ n in atTop, (m n:ℝ)≤(1-ε)*R (S n) (L n))
    (hmCap : ∀ᶠ n in atTop, (m n:ℝ)≤(log n)^(3/5:ℝ))
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n)
    (htEq : ∀ᶠ n : ℕ in atTop, (excess n (k n):ℝ)=(n:ℝ)*exp (-S n))
    (hmert : Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop, m n < f (k n) n := by
  have hRate := harmonic_rate_lower (m:=m) ε (1/10) he he' (by norm_num) hS hSL
    (by filter_upwards [hm2,hmUpper] with n hm2' hmU; exact ⟨by omega,hmU⟩)
  have hTail := Param.omega_tail_phase_lower m hm2 hmCap hmert
  filter_upwards [hRate,hTail,hm2,hk,htEq] with n hrate htail hm2' hk' htEq'
  have hcnt : excess n (k n) ≤ ((Finset.Icc 1 n).filter
      (fun a => m n < a.primeFactors.card)).card := by
    have H : (excess n (k n):ℝ)≤((Finset.Icc 1 n).filter
        (fun a => m n<a.primeFactors.card)).card := by
      rw [htEq']
      exact hrate.trans (by simpa [L] using htail)
    exact_mod_cast H
  exact lower_bound hk' (show 1≤m n by omega) hcnt

end Phase
end Erdos983Intermediate

#print axioms Erdos983Intermediate.f_antitone_above_primes
#print axioms Erdos983Intermediate.Phase.highBad_eventual

#print axioms Erdos983Intermediate.Phase.growth_omega_lower
