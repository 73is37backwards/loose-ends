module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
public import Mathlib.Data.Nat.Choose.Factorization
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators

theorem factorial_valuation_ge_div {n p:ℕ} (hp:Nat.Prime p) : n/p≤n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b:=Nat.log p n+2) (by omega)]
  simpa using (single_le_sum (s:=Ico 1 (Nat.log p n+2)) (f:=fun i=>n/p^i)
    (fun _ _=>Nat.zero_le _) (a:=1) (mem_Ico.mpr ⟨le_rfl,by omega⟩))

theorem div_floor_half {n p:ℕ} (hp:0<p) (hpn:p≤n) :
    (n:ℝ)/(2*(p:ℝ))≤(n/p:ℕ) := by
  have hdiv:1≤n/p := Nat.div_pos hpn hp
  have h := Nat.mod_add_div n p
  have hm := Nat.mod_lt n hp
  have hpq : p≤p*(n/p) := by simpa using Nat.mul_le_mul_left p hdiv
  have hn : n≤2*p*(n/p) := by rw [Nat.mul_assoc]; omega
  apply (div_le_iff₀ (show 0<2*(p:ℝ) by positivity)).mpr
  exact_mod_cast (show n≤(n/p)*(2*p) by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hn)

theorem weighted_prime_harmonic_le {n:ℕ} (hn:2≤n) : primeLogHarmonic n≤2*log (n:ℝ) := by
  have hn0:0<(n:ℝ):=by positivity
  have hpos : 0< (n:ℝ)/2 := by positivity
  have hF : ∀p∈n.primesLE, p∈n.factorial.primeFactors := by
    intro p hp
    have H:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨H.2,Nat.dvd_factorial H.2.pos H.1,Nat.factorial_ne_zero _⟩
  have hs : (n:ℝ)/2*primeLogHarmonic n≤log (n.factorial:ℝ) := by
    unfold primeLogHarmonic
    rw [mul_sum,log_nat_eq_sum_factorization,Finsupp.sum]
    calc
      _ ≤ ∑p∈n.primesLE,(n.factorial.factorization p:ℝ)*log (p:ℝ) := by
        apply sum_le_sum
        intro p hp
        have H := Nat.mem_primesLE.mp hp
        have hdp := div_floor_half H.2.pos H.1
        have hv : (n/p:ℕ)≤n.factorial.factorization p := factorial_valuation_ge_div H.2
        have hr : ((n/p:ℕ):ℝ)≤n.factorial.factorization p := by exact_mod_cast hv
        have hpl : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast H.2.one_lt.le)
        have hh := mul_le_mul_of_nonneg_right (hdp.trans hr) hpl
        convert hh using 1; ring
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp; exact hF p hp
        · intro p hp _
          exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by
            have H : p ∈ n.factorial.primeFactors := by simpa using hp
            exact_mod_cast (Nat.prime_of_mem_primeFactors H).one_lt.le))
  have hfl : log (n.factorial:ℝ)≤(n:ℝ)*log (n:ℝ) := by
    calc
      _ ≤ log ((n:ℝ)^n) := log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
      _ = _ := log_pow _ _
  have h := hs.trans hfl
  apply (mul_le_mul_iff_left₀ hpos).mp
  nlinarith [h]

#print axioms weighted_prime_harmonic_le
end ErdosSarkozySharp
