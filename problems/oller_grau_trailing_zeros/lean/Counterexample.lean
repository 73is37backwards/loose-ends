module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Tactic

@[expose] public section
set_option exponentiation.threshold 10000
set_option maxRecDepth 100000
namespace TrailingZeros
open Finset

def digitSumFuel (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => n%p + digitSumFuel p f (n/p)

theorem digitSumFuel_eq (p f n : ℕ) (hp : 1<p) (hn : n<p^f) :
    digitSumFuel p f n = (p.digits n).sum := by
  induction f generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have H : n=0 := by omega
    subst n
    simp [digitSumFuel]
  | succ f ih =>
    by_cases hz : n=0
    · subst n
      simp only [digitSumFuel,Nat.zero_mod,Nat.zero_div,zero_add,Nat.digits_zero,List.sum_nil]
      rw [ih 0 (by positivity)]
      simp
    · rw [digitSumFuel, Nat.digits_def' hp (Nat.pos_of_ne_zero hz),List.sum_cons]
      rw [ih (n/p) ?_]
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<p)).2
      simpa [pow_succ] using hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem digitCertificate : digitSumFuel 11 5200 (210^2309) = 25700 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem digitLengthBound : 210^2309 < 11^5200 := by decide

theorem digits_certificate : (Nat.digits 11 (2310^2309)).sum = 25700 := by
  rw [show (2310:ℕ)^2309 = 11^2309*210^2309 by rw [←mul_pow]; rfl, Nat.digits_base_pow_mul (by decide : 1<11) (by positivity),List.sum_append,List.sum_replicate]
  simp only [nsmul_zero,zero_add]
  rw [← digitSumFuel_eq 11 5200 (210^2309) (by decide) digitLengthBound, digitCertificate]

def denom (b : ℕ) : ℕ := b.primeFactors.sup fun p => b.factorization p*(p-1)
def trunc (b k : ℕ) : ℕ := (b^k-1)/denom b
noncomputable def trailing (b n : ℕ) : ℕ := multiplicity b n.factorial
noncomputable def eta (b k : ℕ) : ℕ := Nat.log b (trunc b k - trailing b (b^k)) + 1

theorem square_free : Squarefree (2310:ℕ) := by
  change Squarefree (((2*3)*5)*7*11 : ℕ)
  refine (Nat.squarefree_mul (by decide)).2 ⟨?_,(by decide : Nat.Prime 11).squarefree⟩
  refine (Nat.squarefree_mul (by decide)).2 ⟨?_,(by decide : Nat.Prime 7).squarefree⟩
  refine (Nat.squarefree_mul (by decide)).2 ⟨?_,(by decide : Nat.Prime 5).squarefree⟩
  exact (Nat.squarefree_mul (by decide)).2 ⟨(by decide : Nat.Prime 2).squarefree,(by decide : Nat.Prime 3).squarefree⟩

theorem denominator : denom 2310=10 := by
  have H : (2310:ℕ).primeFactors = {2,3,5,7,11} := by
    change (((2*3)*5)*7*11 : ℕ).primeFactors = _
    rw [Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide)]
    rw [(by decide : Nat.Prime 2).primeFactors,(by decide : Nat.Prime 3).primeFactors,(by decide : Nat.Prime 5).primeFactors,(by decide : Nat.Prime 7).primeFactors,(by decide : Nat.Prime 11).primeFactors]
    decide
  unfold denom
  calc
    _ = (2310:ℕ).primeFactors.sup (fun p => p-1) := by
      apply Finset.sup_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree square_free (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),one_mul]
    _ = 10 := by rw [H]; decide

theorem deficit_of_digit_sum (n z : ℕ) (hn : 25700≤n) (_hdiv : 10∣n)
    (hdigits : (Nat.digits 11 n).sum=25700) (hz : 2310^z∣n.factorial) :
    2569 ≤ (n-1)/10-z := by
  have hp : Nat.Prime 11 := by decide
  have hdvd : 11^z∣n.factorial := dvd_trans (pow_dvd_pow_of_dvd (by decide : 11∣2310) z) hz
  have H := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).1 hdvd
  have H' := Nat.sub_one_mul_factorization_factorial (n:=n) hp
  rw [hdigits] at H'
  change 10*n.factorial.factorization 11 = n-25700 at H'
  have hmul := Nat.mul_le_mul_left 10 H
  have hbound : 10*z+25700≤n := by omega
  have hquot : z+2569≤(n-1)/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).2 (by omega)
  omega
end TrailingZeros

namespace TrailingZeros
theorem concrete_defect : 2569≤trunc 2310 2309 - trailing 2310 (2310^2309) := by
  rw [trunc,denominator]
  apply deficit_of_digit_sum
  · have H : 2310^2≤(2310:ℕ)^2309 := Nat.pow_le_pow_right (by decide) (by decide)
    exact (by decide : 25700≤2310^2).trans H
  · exact dvd_trans (by decide : 10∣2310) (dvd_pow_self _ (by decide))
  · exact digits_certificate
  · exact pow_multiplicity_dvd _ _
theorem conjecture26_refuted :
    Squarefree (2310:ℕ) ∧ 0<(2309:ℕ) ∧
    Nat.log 2310 (2309:ℕ)+1 < eta 2310 2309 := by
  refine ⟨square_free,by decide,?_⟩
  have H : 1≤Nat.log 2310 (trunc 2310 2309 - trailing 2310 (2310^2309)) :=
    Nat.le_log_of_pow_le (by decide : 1<2310) ((by decide : 2310^1≤2569).trans concrete_defect)
  rw [eta,show Nat.log 2310 (2309:ℕ)=0 by decide]
  omega
end TrailingZeros
