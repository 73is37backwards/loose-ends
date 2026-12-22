module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace ZelinskyPrimitive

def Tau (n : ℕ) : Prop := 0<n ∧ n.divisors.card ∣ n

/-- A one-prime generator of exponent e, in Zelinsky's sense. -/
def OneGenerator (m e : ℕ) : Prop :=
  Tau m ∧ 0 < e ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ m → Tau (q^e*m)

def OnePrimitive (n : ℕ) : Prop :=
  Tau n ∧ ¬ ∃ m e p : ℕ, OneGenerator m e ∧ p.Prime ∧ ¬p∣m ∧ n=p^e*m

private theorem tau_pow (p e : ℕ) (hp : p.Prime) : (p^e).divisors.card = e+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private theorem factorization_le_log (n q : ℕ) (hn : n≠0) (hq : q.Prime) :
    n.factorization q ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.pow_le_pow_left hq.two_le _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n q))

private theorem not_dvd_tau_of_large_prime (n p : ℕ) (hn : n≠0) (hp : p.Prime)
    (hlarge : Nat.log 2 n + 1 < p) : ¬ p ∣ n.divisors.card := by
  rw [Nat.card_divisors hn]
  have H (q : ℕ) (hq : q ∈ n.primeFactors) : ¬p ∣ n.factorization q+1 := by
    have hh := factorization_le_log n q hn (Nat.prime_of_mem_primeFactors hq)
    intro hd
    have := Nat.le_of_dvd (show 0<n.factorization q+1 by omega) hd
    omega
  generalize n.primeFactors = s at H ⊢
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | insert a s has ih =>
    rw [prod_insert has]
    intro hd
    rcases hp.dvd_mul.mp hd with ha | hs
    · exact H a (mem_insert_self _ _) ha
    · exact ih (fun q hq => H q (mem_insert_of_mem hq)) hs

theorem primitive_prime_bound (n p : ℕ) (hn : OnePrimitive n) (hp : p.Prime) (hd : p∣n) :
    p ≤ Nat.log 2 n+1 := by
  by_contra! hlarge
  obtain ⟨⟨hnp, hnt⟩, hprim⟩ := hn
  have hn0 : n≠0 := by omega
  have hpt := not_dvd_tau_of_large_prime n p hn0 hp hlarge
  let e := n.factorization p
  let m := n / p^e
  have he : 0<e := hp.factorization_pos_of_dvd hn0 hd
  have hpm : ¬p∣m := Nat.not_dvd_ordCompl hp hn0
  have hmpos : 0<m := Nat.ordCompl_pos p hn0
  have heq : p^e*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hc : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  have htau : n.divisors.card=(e+1)*m.divisors.card := by
    rw [← heq, (hc.pow_left e).card_divisors_mul, tau_pow p e hp]
  have hcop := (hp.coprime_iff_not_dvd.mpr hpt).symm.pow_right e
  have hdiv : n.divisors.card∣m := by
    apply hcop.dvd_of_dvd_mul_left
    simpa only [heq] using hnt
  have hgen : OneGenerator m e := by
    refine ⟨⟨hmpos,?_⟩,he,?_⟩
    · exact (show m.divisors.card ∣ n.divisors.card from by rw [htau]; exact dvd_mul_left _ _).trans hdiv
    · intro q hq hqm
      have hqc := hq.coprime_iff_not_dvd.mpr hqm
      have hqp := hq.pos
      refine ⟨by positivity,?_⟩
      rw [(hqc.pow_left e).card_divisors_mul, tau_pow q e hq, ← htau]
      exact hdiv.trans (dvd_mul_left _ _)
  exact hprim ⟨m,e,p,hgen,hp,hpm,heq.symm⟩

noncomputable def tauFinset (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter Tau

noncomputable def primitiveFinset (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter OnePrimitive

theorem mem_tauFinset {n N : ℕ} : n ∈ tauFinset N ↔ n≤N ∧ Tau n := by
  simp [tauFinset]
theorem mem_primitiveFinset {n N : ℕ} : n ∈ primitiveFinset N ↔ n≤N ∧ OnePrimitive n := by
  simp [primitiveFinset]

theorem primitive_count_bound (N : ℕ) :
    (primitiveFinset N).card ≤ 2 ^ (Nat.primesBelow (Nat.log 2 N+2)).card * N.sqrt := by
  apply le_trans (Finset.card_le_card ?_) (Nat.smoothNumbersUpTo_card_le N (Nat.log 2 N+2))
  intro n hn
  obtain ⟨hnN,hprim⟩ := mem_primitiveFinset.mp hn
  rw [Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers']
  exact ⟨hnN, fun p hp hd => lt_of_le_of_lt (primitive_prime_bound n p hprim hp hd)
    (by have := Nat.log_monotone (b:=2) hnN; omega)⟩

theorem tau_eight_prime (p : ℕ) (hp : p.Prime) (hne : p≠2) : Tau (8*p) := by
  have hc : Nat.Coprime 2 p := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have hc' : Nat.Coprime 8 p := by simpa using hc.pow_left 3
  have hpp := hp.pos
  refine ⟨by positivity,?_⟩
  rw [hc'.card_divisors_mul, show (8:ℕ).divisors.card=4 by decide,
    show p.divisors.card=2 by simpa using tau_pow p 1 hp]
  simp

/-- Injection p ↦ 8p gives lower bound with only p=2 excluded. -/
theorem tau_count_lower (X N : ℕ) (hXN : 8*X≤N) :
    (Nat.primesLE X).card ≤ (tauFinset N).card + 1 := by
  let S := (Nat.primesLE X).erase 2
  have hh : S.card ≤ (tauFinset N).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => 8*p)
    · intro p hp
      obtain ⟨hpne,hp'⟩ := mem_erase.mp hp
      obtain ⟨hpX,hprime⟩ := Nat.mem_primesLE.mp hp'
      exact mem_tauFinset.mpr ⟨(Nat.mul_le_mul_left 8 hpX).trans hXN,tau_eight_prime p hprime hpne⟩
    · intro p hp q hq he
      dsimp at he
      omega
  have hh' : (Nat.primesLE X).card ≤ S.card+1 := by
    by_cases h : 2∈Nat.primesLE X
    · simp [S,card_erase_of_mem h]; omega
    · simp [S,erase_eq_of_notMem h]
  omega

end ZelinskyPrimitive
