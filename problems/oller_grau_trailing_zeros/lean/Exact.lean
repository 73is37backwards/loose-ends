module

public import problems.oller_grau_trailing_zeros.lean.Counterexample

@[expose] public section
open Finset
set_option exponentiation.threshold 10000
set_option maxRecDepth 100000

namespace TrailingZeros
theorem prime_factors : (2310:ℕ).primeFactors = {2,3,5,7,11} := by
  change (((2*3)*5)*7*11 : ℕ).primeFactors = _
  rw [Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide)]
  rw [(by decide : Nat.Prime 2).primeFactors,(by decide : Nat.Prime 3).primeFactors,(by decide : Nat.Prime 5).primeFactors,(by decide : Nat.Prime 7).primeFactors,(by decide : Nat.Prime 11).primeFactors]
  decide

theorem factorial_val_ge_div (p n : ℕ) (hp : p.Prime) :
    n/p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b:=Nat.log p n+2) (by omega)]
  simpa using (Finset.single_le_sum (f:=fun i=>n/p^i)
    (fun i (_ : i∈Ico 1 (Nat.log p n+2))=>Nat.zero_le _) (by simp : 1∈Ico 1 (Nat.log p n+2)))

theorem trailing_exact_of_digits (n : ℕ) (hn : 25700≤n)
    (hdigits : (Nat.digits 11 n).sum=25700) :
    trailing 2310 n = n.factorial.factorization 11 := by
  let z := n.factorial.factorization 11
  have hp : Nat.Prime 11 := by decide
  have hN : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hz : 10*z = n-25700 := by
    have H := Nat.sub_one_mul_factorization_factorial (n:=n) hp
    rw [hdigits] at H
    exact H
  have hzu : z≤n/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).2 (by omega)
  apply le_antisymm
  · have H : 2310^(trailing 2310 n)∣n.factorial := pow_multiplicity_dvd _ _
    have hdvd : 11^(trailing 2310 n)∣n.factorial :=
      dvd_trans (pow_dvd_pow_of_dvd (by decide : 11∣2310) _) H
    exact (hp.pow_dvd_iff_le_factorization hN).1 hdvd
  · unfold trailing
    apply (Nat.pow_dvd_iff_le_multiplicity (by decide : 2310≠1) hN).1
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide : (2310:ℕ)≠0)) hN]
    intro p
    rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
    by_cases hm : p∈(2310:ℕ).primeFactors
    · have hp' := Nat.prime_of_mem_primeFactors hm
      rw [Nat.factorization_eq_one_of_squarefree square_free hp' (Nat.dvd_of_mem_primeFactors hm),mul_one]
      rw [prime_factors] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact le_rfl | exact hzu.trans ((Nat.div_le_div_left (by decide) (by decide)).trans (factorial_val_ge_div _ _ hp'))
    · have H : (2310:ℕ).factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hm)
      rw [H,mul_zero]
      exact Nat.zero_le _

theorem exact_defects_of_digits (n : ℕ) (hn : 25700≤n) (hdiv : 10∣n)
    (hdigits : (Nat.digits 11 n).sum=25700) :
    (n-1)/10-trailing 2310 n=2569 ∧ n/10-trailing 2310 n=2570 := by
  rw [trailing_exact_of_digits _ hn hdigits]
  have heq : 10*n.factorial.factorization 11=n-25700 := by
    have H' := Nat.sub_one_mul_factorization_factorial (n:=n) (by decide : Nat.Prime 11)
    rw [hdigits] at H'
    exact H'
  have Hmod := Nat.mod_eq_zero_of_dvd hdiv
  have Hdiv := Nat.mod_add_div n 10
  constructor <;> omega

theorem concrete_defects_exact :
    trunc 2310 2309 - trailing 2310 (2310^2309) = 2569 ∧
    (2310:ℕ)^2309/10 - trailing 2310 (2310^2309)=2570 := by
  rw [trunc,denominator]
  apply exact_defects_of_digits
  · have H : 2310^2≤(2310:ℕ)^2309 := Nat.pow_le_pow_right (by decide) (by decide)
    exact (by decide : 25700≤2310^2).trans H
  · exact dvd_trans (by decide : 10∣2310) (dvd_pow_self _ (by decide))
  · exact digits_certificate

theorem concrete_trailing_exact :
    trailing 2310 (2310^2309) = ((2310:ℕ)^2309).factorial.factorization 11 := by
  apply trailing_exact_of_digits
  · have H : 2310^2≤(2310:ℕ)^2309 := Nat.pow_le_pow_right (by decide) (by decide)
    exact (by decide : 25700≤2310^2).trans H
  · exact digits_certificate

theorem eta_exact : eta 2310 2309=2 := by rw [eta,concrete_defects_exact.1]; decide

theorem ordinary_eta_exact :
    Nat.log 2310 ((2310:ℕ)^2309/10-trailing 2310 (2310^2309))+1=2 := by
  rw [concrete_defects_exact.2]; decide
end TrailingZeros
