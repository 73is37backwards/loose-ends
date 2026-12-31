module
public import problems.erdos_sarkozy_divisor_constant.lean.Profile
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

theorem weighted_subset_count {I : Type*} [DecidableEq I] (P : Finset I)
    (w : I → ℝ) (hw : ∀ i∈P, 0≤w i) (hs : ∑ i∈P,w i≤1)
    (B : Finset (Finset I)) (hB : B ⊆ P.powerset) (C : ℝ)
    (hprod : ∀ S∈B, exp (-C) ≤ ∏ i∈S,w i) :
    (B.card:ℝ) ≤ exp (C+1) := by
  have h1 : (B.card:ℝ)*exp (-C) ≤ ∑ S∈B, ∏ i∈S,w i := by
    simpa using sum_le_sum hprod
  have h2 : (∑ S∈B, ∏ i∈S,w i) ≤ ∏ i∈P, (1+w i) := by
    rw [prod_one_add]
    apply sum_le_sum_of_subset_of_nonneg hB
    intro S hS _
    exact prod_nonneg (fun i hi => hw i (mem_powerset.mp hS hi))
  have h3 : (∏ i∈P, (1+w i)) ≤ exp 1 := by
    calc
      _ ≤ ∏ i∈P, exp (w i) := Finset.prod_le_prod₀ (fun i hi=>by linarith [hw i hi]) (fun i _=> by linarith [Real.add_one_le_exp (w i)])
      _ = exp (∑ i∈P,w i) := (Real.exp_sum _ _).symm
      _ ≤ _ := exp_le_exp.mpr hs
  have h4 := h1.trans (h2.trans h3)
  have hp := Real.exp_pos C
  rw [Real.exp_add]
  calc
    (B.card:ℝ) = ((B.card:ℝ)*exp (-C))*exp C := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, exp_zero, mul_one]
    _ ≤ exp 1 * exp C := mul_le_mul_of_nonneg_right h4 hp.le
    _ = _ := mul_comm _ _

theorem prime_log_weight_sum {N x : ℕ} (hN:1≤N) (hx:2≤x) (hNx:N≤x) :
    (∑ p∈N.primeFactors, log (p:ℝ)/log (x:ℝ)) ≤ 1 := by
  have hxp : 0 < log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  rw [← sum_div]
  apply (div_le_iff₀ hxp).mpr
  rw [one_mul, ← log_prod (fun p hp=> by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod]
  have hdiv := Nat.prod_primeFactors_dvd N
  have hle := Nat.le_of_dvd (by omega : 0<N) hdiv
  have hpos : 0 < ∏p∈N.primeFactors,p := prod_pos (fun p hp=> (Nat.prime_of_mem_primeFactors hp).pos)
  exact log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle.trans hNx)

theorem ell_mono_from_two {n x:ℕ} (hn:2≤n) (hnx:n≤x) : ell n≤ell x := by
  unfold ell
  have hnp:0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  exact log_le_log hnp (log_le_log (by positivity) (by exact_mod_cast hnx))

theorem weighted_divisor_bound {A : Set ℕ} {N x:ℕ} (hN:1≤N) (hx:2≤x) (hNx:N≤x)
    (C:ℝ) (hgood:∀n∈A, Squarefree n) (hscore:∀n∈A,n∣N→
      ∑p∈n.primeFactors,(ell x-ell p)≤C) :
    (d A N:ℝ) ≤ exp (C+1) := by
  classical
  let T := N.divisors.filter (·∈A)
  let B := T.image Nat.primeFactors
  have hT : ∀ n∈T,n∈A ∧ n∣N := by
    intro n hn
    exact ⟨(mem_filter.mp hn).2,(Nat.mem_divisors.mp ((mem_filter.mp hn).1)).1⟩
  have hBij : B.card=T.card := card_image_of_injOn (by
    intro n hn m hm he
    rw [← Nat.prod_primeFactors_of_squarefree (hgood n (hT n hn).1), ← Nat.prod_primeFactors_of_squarefree (hgood m (hT m hm).1), he])
  have hB : B⊆N.primeFactors.powerset := by
    intro S hS
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hS
    exact mem_powerset.mpr (Nat.primeFactors_mono (hT n hn).2 (by omega))
  have hxp : 0 < log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have hh : ∀ S∈B, exp (-C)≤∏p∈S, log (p:ℝ)/log (x:ℝ) := by
    intro S hS
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hS
    calc
      exp (-C) ≤ exp (∑p∈n.primeFactors,-(ell x-ell p)) := by
        apply exp_le_exp.mpr
        rw [sum_neg_distrib]
        linarith [hscore n (hT n hn).1 (hT n hn).2]
      _ = ∏p∈n.primeFactors, log (p:ℝ)/log (x:ℝ) := by
        rw [exp_sum]
        apply prod_congr rfl
        intro p hp
        have hpp : 0<log (p:ℝ) := log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
        unfold ell
        rw [neg_sub, exp_sub, exp_log hpp, exp_log hxp]
  have h := weighted_subset_count N.primeFactors (fun p=>log (p:ℝ)/log (x:ℝ))
    (fun p hp=>div_nonneg (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)) hxp.le)
    (prime_log_weight_sum hN hx hNx) B hB C hh
  change (T.card:ℝ) ≤ _
  rwa [hBij] at h

end ErdosSarkozySharp
