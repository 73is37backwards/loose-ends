module

public import problems.zelinsky_primitive_density.lean.Literal
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Factorization.Divisors
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace ZelinskyAncestor
open ZelinskyPrimitive

def Direct (m n : ℕ) : Prop :=
  ∃ (r : ℕ) (e p : Fin r → ℕ),
    Generator m r e ∧ Function.Injective p ∧
    (∀ i, (p i).Prime ∧ ¬p i∣m) ∧ n=(∏ i, p i^e i)*m

def Ancestor (k n : ℕ) : Prop := Relation.TransGen Direct k n

theorem large_prime_tuple (r N : ℕ) :
    ∃ p : Fin r→ℕ, Function.Injective p ∧ ∀ i, N < p i ∧ (p i).Prime := by
  induction r generalizing N with
  | zero =>
    exact ⟨Fin.elim0,fun a => a.elim0,fun a=>a.elim0⟩
  | succ r ih =>
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (N+1)
    obtain ⟨p,hpi,hp⟩ := ih q
    refine ⟨Fin.cons q p,?_,?_⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ b =>
          simp at hab
          have := (hp b).1
          omega
      | succ a =>
        induction b using Fin.cases with
        | zero =>
          simp at hab
          have := (hp a).1
          omega
        | succ b =>
          simp only [Fin.cons_succ] at hab
          exact congrArg Fin.succ (hpi hab)
    · intro i
      induction i using Fin.cases with
      | zero => simpa using And.intro (show N < q by omega) hprime
      | succ i =>
        simpa using And.intro (show N < p i by have := (hp i).1; omega) (hp i).2

theorem tau_product {r m : ℕ} (p e : Fin r → ℕ) (hi : Function.Injective p)
    (hp : ∀ i, (p i).Prime ∧ ¬p i∣m) :
    ((∏ i, p i^e i)*m).divisors.card=(∏ i, (e i+1))*m.divisors.card := by
  classical
  have H (s : Finset (Fin r)) :
      ((∏ i∈s, p i^e i)*m).divisors.card=(∏ i∈s, (e i+1))*m.divisors.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hcp : Nat.Coprime (p a) (∏ i∈s, p i^e i) := by
        apply Nat.Coprime.prod_right
        intro i his
        apply Nat.Coprime.pow_right
        apply (hp a).1.coprime_iff_not_dvd.mpr
        intro hd
        have h := (Nat.prime_dvd_prime_iff_eq (hp a).1 (hp i).1).mp hd
        exact ha (hi h ▸ his)
      have hcm : Nat.Coprime (p a) m := (hp a).1.coprime_iff_not_dvd.mpr (hp a).2
      have hcop : Nat.Coprime (p a^e a) ((∏ i∈s, p i^e i)*m) :=
        (hcp.mul_right hcm).pow_left _
      rw [prod_insert ha,prod_insert ha,mul_assoc,hcop.card_divisors_mul,ih]
      have hpow : (p a^e a).divisors.card=e a+1 := by
        rw [←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow (hp a).1]
      rw [hpow,mul_assoc]
  exact H univ

theorem generator_divides {m r : ℕ} {e : Fin r → ℕ} (hg : Generator m r e) :
    m.divisors.card*(∏ i, (e i+1))∣m := by
  let K := m.divisors.card*(∏ i, (e i+1))
  have hm := hg.1
  have hm0 : m≠0 := ne_of_gt hm
  have hK : 0 < K := by
    dsimp [K]
    rw [Nat.card_divisors hm0]
    positivity
  obtain ⟨p,hi,hp⟩ := large_prime_tuple r (m+K)
  have hpm : ∀ i, (p i).Prime ∧ ¬p i∣m := by
    intro i
    refine ⟨(hp i).2,?_⟩
    intro hd
    have := Nat.le_of_dvd hm hd
    have := (hp i).1
    omega
  have h := (hg.2.2.2 p hi hpm).2
  rw [tau_product p e hi hpm,mul_comm (∏ i, (e i+1)) m.divisors.card] at h
  change K∣(∏ i, p i^e i)*m at h
  have hc : Nat.Coprime K (∏ i, p i^e i) := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro i
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (hp i).2.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd hK hd
    have := (hp i).1
    omega
  exact hc.dvd_of_dvd_mul_left h

theorem exponent_dvd_of_generator {m r : ℕ} {e : Fin r → ℕ} (hg : Generator m r e) (i : Fin r) :
    e i+1∣m := by
  exact ((Finset.dvd_prod_of_mem (fun j => e j+1) (mem_univ i)).trans (dvd_mul_left _ _)).trans (generator_divides hg)

theorem direct_dvd {m n : ℕ} (h : Direct m n) : m∣n := by
  obtain ⟨r,e,p,hg,hi,hp,rfl⟩ := h
  exact dvd_mul_left _ _

theorem direct_tau {m n : ℕ} (h : Direct m n) : Tau m ∧ Tau n := by
  obtain ⟨r,e,p,hg,hi,hp,rfl⟩ := h
  exact ⟨⟨hg.1,(dvd_mul_right _ _).trans (generator_divides hg)⟩,hg.2.2.2 p hi hp⟩

theorem factorization_generated {m r : ℕ} {e p : Fin r→ℕ}
    (hm : 0<m) (hp : ∀ i, (p i).Prime ∧ ¬p i∣m) (q : ℕ) :
    ((∏ i, p i^e i)*m).factorization q =
      (∑ i, e i*(p i).factorization q)+m.factorization q := by
  have hprod : (∏ i, p i^e i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (hp i).1.ne_zero)
  rw [Nat.factorization_mul hprod hm.ne',Nat.factorization_prod (fun i _=>pow_ne_zero _ (hp i).1.ne_zero)]
  simp [Finsupp.add_apply,Finsupp.finsetSum_apply,Nat.factorization_pow,Finsupp.smul_apply]

theorem direct_exponent_preserved {m n q : ℕ} (h : Direct m n) (hq : q.Prime) (hd : q∣m) :
    n.factorization q=m.factorization q := by
  obtain ⟨r,e,p,hg,hi,hp,rfl⟩ := h
  rw [factorization_generated hg.1 hp]
  have hs : ∑ i, e i*(p i).factorization q=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : q≠p i := fun hh=>(hp i).2 (hh ▸ hd)
    have hnd : ¬q∣p i := fun hh=>hne ((Nat.prime_dvd_prime_iff_eq hq (hp i).1).mp hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd,mul_zero]
  rw [hs,zero_add]

theorem odd_tau_square {n : ℕ} (ht : Tau n) (ho : Odd n) : IsSquare n := by
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  rw [Nat.even_iff]
  by_contra h
  have h2 : 2∣n.factorization p+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hfact : 0<n.factorization p := by omega
  have hmem : p∈n.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_iff_one_le_factorization ht.1.ne').mpr hfact,ht.1.ne'⟩
  have hd := h2.trans (Finset.dvd_prod_of_mem (fun q=>n.factorization q+1) hmem)
  rw [←Nat.card_divisors ht.1.ne'] at hd
  have hh := Nat.dvd_iff_mod_eq_zero.mp (hd.trans ht.2)
  rw [Nat.odd_iff] at ho
  omega

theorem first_even_step {m n : ℕ} (hdirect : Direct m n) (ho : Odd m) (h2 : 2∣n) :
    n.factorization 2+1∣m := by
  obtain ⟨r,e,p,hg,hi,hp,hn⟩ := hdirect
  have hmt : ¬2∣m := by intro h; have := Nat.dvd_iff_mod_eq_zero.mp h; rw [Nat.odd_iff] at ho; omega
  have hnpos : 0<n := by rw [hn]; exact (hg.2.2.2 p hi hp).1
  have hnexp : 0<n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hnpos.ne' h2
  have hfac : n.factorization 2=(∑ i, e i*(p i).factorization 2) := by
    rw [hn,factorization_generated hg.1 hp,Nat.factorization_eq_zero_of_not_dvd hmt,add_zero]
  have hex : ∃ i, p i=2 := by
    by_contra! h
    have hs : ∑ i, e i*(p i).factorization 2=0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hnd : ¬2∣p i := by
        intro hh
        exact h i ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp i).1).mp hh).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hnd,mul_zero]
    omega
  obtain ⟨i,hi2⟩ := hex
  have hs : ∑ j, e j*(p j).factorization 2=e i := by
    rw [Finset.sum_eq_single i]
    · rw [hi2,Nat.prime_two.factorization_self, mul_one]
    · intro j _ hj
      have hnd : ¬2∣p j := by
        intro hh
        have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp j).1).mp hh
        exact hj (hi (h.symm.trans hi2.symm))
      rw [Nat.factorization_eq_zero_of_not_dvd hnd,mul_zero]
    · simp
  rw [hfac,hs]
  exact exponent_dvd_of_generator hg i

theorem ancestor_dvd {k n : ℕ} (h : Ancestor k n) : k∣n := by
  induction h with
  | single h => exact direct_dvd h
  | tail h hd ih => exact ih.trans (direct_dvd hd)

theorem ancestor_tau {k n : ℕ} (h : Ancestor k n) : Tau k ∧ Tau n := by
  induction h with
  | single h => exact direct_tau h
  | tail h hd ih => exact ⟨ih.1,(direct_tau hd).2⟩

theorem even_ancestor_exponent {k n : ℕ} (h : Ancestor k n) (hk : 2∣k) :
    n.factorization 2=k.factorization 2 := by
  induction h with
  | single h => exact direct_exponent_preserved h Nat.prime_two hk
  | tail h hd ih =>
    exact (direct_exponent_preserved hd Nat.prime_two (hk.trans (ancestor_dvd h))).trans ih

theorem odd_ancestor_square_divisor {k n : ℕ} (h : Ancestor k n) (hk : Odd k) (hn : 2∣n) :
    ∃ m, Odd m ∧ Tau m ∧ IsSquare m ∧ n.factorization 2+1∣m ∧ m∣n := by
  induction h with
  | single h =>
    exact ⟨k,hk,(direct_tau h).1,odd_tau_square (direct_tau h).1 hk,first_even_step h hk hn,direct_dvd h⟩
  | @tail a b h hd ih =>
    by_cases h2 : 2∣a
    · obtain ⟨m,hm,ht,hs,hdiv,hda⟩ := ih h2
      rw [←direct_exponent_preserved hd Nat.prime_two h2] at hdiv
      exact ⟨m,hm,ht,hs,hdiv,hda.trans (direct_dvd hd)⟩
    · have ha : Odd a := by rw [Nat.odd_iff]; have := Nat.dvd_iff_mod_eq_zero.not.mp h2; omega
      have hta := (direct_tau hd).1
      exact ⟨a,ha,hta,odd_tau_square hta ha,first_even_step hd ha hn,direct_dvd hd⟩
#print axioms odd_ancestor_square_divisor
end ZelinskyAncestor
