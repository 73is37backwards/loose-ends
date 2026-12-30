module
public import problems.erdos_0983.lean.Exceptional
public import problems.erdos_0983.lean.phase.Parameters
public import problems.erdos_0983.lean.phase.FiniteUpper
@[expose] public section

open Filter Real Finset
open scoped Topology BigOperators

namespace Erdos983Intermediate.Phase

noncomputable def highBad (n u : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun a => u < a.primeFactors.card)
noncomputable def lowBad (n y K : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun a => K < (y.primesLE.filter (fun p => p∣a)).card)

theorem highBad_moment (n u : ℕ) {z : ℝ} (hz : 1≤z) :
    ((highBad n u).card:ℝ)*z^(u+1) ≤ (n:ℝ)*∏ p ∈ n.primesLE, (1+(z-1)/(p:ℝ)) := by
  apply Erdos983Intermediate.Finite.small_prime_tail n n.primesLE (highBad n u) (fun p hp => (Nat.mem_primesLE.mp hp).2) hz (u+1)
  · intro a ha
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    omega
  · intro a ha
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have H := (Finset.mem_filter.mp ha).2
    have hsub : a.primeFactors ⊆ n.primesLE.filter (fun p => p ∣ a) := by
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (by omega : 0<a) hpd).trans hu,Nat.prime_of_mem_primeFactors hp⟩,hpd⟩
    exact (by omega : u+1≤a.primeFactors.card).trans (Finset.card_le_card hsub)

theorem lowBad_moment (n y K : ℕ) {z : ℝ} (hz : 1≤z) :
    ((lowBad n y K).card:ℝ)*z^(K+1) ≤ (n:ℝ)*∏ p ∈ y.primesLE, (1+(z-1)/(p:ℝ)) := by
  apply Erdos983Intermediate.Finite.small_prime_tail n y.primesLE (lowBad n y K) (fun p hp => (Nat.mem_primesLE.mp hp).2) hz (K+1)
  · intro a ha
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    omega
  · intro a ha
    have H := (Finset.mem_filter.mp ha).2
    omega

theorem phaseBad_card_le (n y u K : ℕ) :
    (phaseBad n y u K).card ≤ (highBad n u).card+(lowBad n y K).card := by
  classical
  have H : phaseBad n y u K ⊆ highBad n u ∪ lowBad n y K := by
    intro a ha
    obtain ⟨hI,hg⟩ := Finset.mem_filter.mp ha
    change ¬ (a.primeFactors.card≤u ∧ (y.primesLE.filter (fun p => p∣a)).card≤K) at hg
    by_cases h : a.primeFactors.card≤u
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hI,by omega⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hI,by omega⟩))
  exact (Finset.card_le_card H).trans (Finset.card_union_le _ _)

theorem normalized_count_le {n t k : ℕ} {S z P A : ℝ}
    (hz : 0<z) (_hA : 0≤A)
    (ht : (n:ℝ)*exp (-S)≤t)
    (hcnt : A*z^k ≤ (n:ℝ)*P)
    (hnorm : exp S*P/z^k ≤ 1/16) :
    A ≤ (t:ℝ)/16 := by
  have hp : 0<z^k := by positivity
  calc
    _ ≤ (n:ℝ)*P/z^k := (le_div_iff₀ hp).mpr hcnt
    _ = ((n:ℝ)*exp (-S))*(exp S*P/z^k) := by
      rw [Real.exp_neg]
      field_simp
    _ ≤ ((n:ℝ)*exp (-S))*(1/16) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ _ := by linarith

theorem phaseBad_eventual {S : ℕ→ℝ} {t u K : ℕ→ℕ} (ε M : ℝ)
    (he : 0<ε) (he' : ε<1) (hM : 0<M)
    (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hu : ∀ᶠ n in atTop, (1+ε/2)*R (S n) (L n) ≤ ((u n+1:ℕ):ℝ))
    (hK : ∀ᶠ n in atTop, (1+ε/2)*(S n/log (S n)) ≤ ((K n+1:ℕ):ℝ))
    (hm : PublishedMertensUpper)
    (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-S n)≤t n)
    (hsmall : Tendsto (fun n => S n/log n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (phaseBad n (y M S n) (u n) (K n)).card≤t n/4 := by
  have H1 := high_moment_normalized ε he he' hS hSL hu hm
  have H2 := low_moment_normalized ε M he he' hM hS hK hm
  have H3 := high_penalty ε 0 he he' hS hSL hu
  have H4 := low_penalty ε 0 he he' hS hK
  filter_upwards [H1.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    H2.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),H3,H4,ht,
    (excess_tendsto ht hsmall).eventually_ge_atTop 8] with n hH hL hzH hzL htn ht8
  have hhigh := normalized_count_le (z:=zHigh ε S n) (k:=u n+1)
    (show 0<zHigh ε S n by linarith [hzH.1]) (Nat.cast_nonneg _) htn
    (highBad_moment n (u n) hzH.1) hH.le
  have hlow := normalized_count_le (z:=zLow ε S n) (k:=K n+1)
    (show 0<zLow ε S n by linarith [hzL.1]) (Nat.cast_nonneg _) htn
    (lowBad_moment n (y M S n) (K n) hzL.1) hL.le
  have hsum : ((phaseBad n (y M S n) (u n) (K n)).card:ℝ) ≤ (t n:ℝ)/8 := by
    have H := phaseBad_card_le n (y M S n) (u n) (K n)
    have H' : ((phaseBad n (y M S n) (u n) (K n)).card:ℝ) ≤ (highBad n (u n)).card + (lowBad n (y M S n) (K n)).card := by exact_mod_cast H
    linarith
  exact_mod_cast hsum.trans (excess_div_lower (t n) (by exact_mod_cast ht8))

end Erdos983Intermediate.Phase
