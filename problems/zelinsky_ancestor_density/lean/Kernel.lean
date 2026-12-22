module

public import problems.zelinsky_ancestor_density.lean.Structure

@[expose] public section

open Finset
namespace ZelinskyAncestor
open ZelinskyPrimitive

theorem squarefree_kernel_card_le {e v u : ℕ} (ht : Tau (2^e*v^2*u))
    (hv : Odd v) (hu : Odd u) (hs : Squarefree u) :
    u.primeFactors.card≤e := by
  let n := 2^e*v^2*u
  have hn : n≠0 := ne_of_gt ht.1
  have hv0 : v≠0 := by rw [Nat.odd_iff] at hv; omega
  have hu0 : u≠0 := by rw [Nat.odd_iff] at hu; omega
  have hv2 : ¬2∣v := by rw [Nat.odd_iff] at hv; intro h; have := Nat.dvd_iff_mod_eq_zero.mp h; omega
  have hu2 : ¬2∣u := by rw [Nat.odd_iff] at hu; intro h; have := Nat.dvd_iff_mod_eq_zero.mp h; omega
  have hf (p : ℕ) : n.factorization p=
      (2^e).factorization p + 2*v.factorization p +u.factorization p := by
    dsimp [n]
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero _ hv0)) hu0,
      Nat.factorization_mul (by positivity) (pow_ne_zero _ hv0)]
    simp [Nat.factorization_pow,Finsupp.smul_apply]
  have h2e : n.factorization 2=e := by
    rw [hf, Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hv2,Nat.factorization_eq_zero_of_not_dvd hu2]
    omega
  have hdiv (p : ℕ) (hp : p∈u.primeFactors) : 2∣n.factorization p+1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpne : p≠2 := by intro h; exact hu2 (h ▸ hd)
    have hpos := hprime.factorization_pos_of_dvd hu0 hd
    have hle := (Nat.squarefree_iff_factorization_le_one hu0).mp hs p
    have hfact : u.factorization p=1 := by omega
    have hzero : (2^e).factorization p=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      exact hpne ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h))
    rw [hf,hzero,hfact]
    exact ⟨v.factorization p+1,by omega⟩
  have hdivprod : 2^u.primeFactors.card∣∏ p ∈ u.primeFactors, (n.factorization p+1) := by
    rw [← Finset.prod_const]
    exact prod_dvd_prod_of_dvd _ _ hdiv
  have hsub : u.primeFactors⊆n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left _ _),hn⟩
  have hdivprod' := hdivprod.trans (prod_dvd_prod_of_subset _ _ (fun p=>n.factorization p+1) hsub)
  rw [← Nat.card_divisors hn] at hdivprod'
  have hd := hdivprod'.trans ht.2
  have hh := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
  rw [h2e] at hh
  exact hh

#print axioms squarefree_kernel_card_le

theorem squarefree_square_divisor {d s v : ℕ} (hd0 : d≠0) (hs0 : s≠0) (hv0 : v≠0)
    (hd : Squarefree d) : d*s^2∣v^2 ↔ d*s∣v := by
  constructor
  · intro h
    apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hd0 hs0) hv0).1
    intro p hp
    have hh := (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hd0 (pow_ne_zero _ hs0)) (pow_ne_zero _ hv0)).2 h p hp
    rw [Nat.factorization_mul hd0 (pow_ne_zero _ hs0), Finsupp.add_apply,Nat.factorization_pow,Nat.factorization_pow] at hh
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at hh
    rw [Nat.factorization_mul hd0 hs0,Finsupp.add_apply]
    have hdp := (Nat.squarefree_iff_factorization_le_one hd0).mp hd p
    omega
  · intro h
    obtain ⟨k,hk⟩ := h
    refine ⟨d*k^2,?_⟩
    rw [hk]
    ring

theorem divisor_square_identity (d s : ℕ) : (d*s)^2=(d*s^2)*d := by ring

/-- If an odd square divides 2^e*v²*u with u odd squarefree and v odd,
its square root divides v. -/
theorem odd_square_root_dvd {w e v u : ℕ} (hw : Odd w) (hv : Odd v) (hu : Odd u)
    (hs : Squarefree u) (hdiv : w^2∣2^e*v^2*u) : w∣v := by
  have hw0 : w≠0 := by rw [Nat.odd_iff] at hw; omega
  have hv0 : v≠0 := by rw [Nat.odd_iff] at hv; omega
  have hu0 : u≠0 := by rw [Nat.odd_iff] at hu; omega
  have h2v0 : 2^e*v^2≠0 := mul_ne_zero (by positivity) (pow_ne_zero _ hv0)
  have hn0 : 2^e*v^2*u≠0 := mul_ne_zero h2v0 hu0
  apply (Nat.factorization_prime_le_iff_dvd hw0 hv0).1
  intro p hp
  by_cases he : p=2
  · subst p
    have hh : ¬2∣w := by rw [Nat.odd_iff] at hw; intro h; have := Nat.dvd_iff_mod_eq_zero.mp h; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hh]
    exact Nat.zero_le _
  · have hh := (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hw0) hn0).2 hdiv p hp
    rw [Nat.factorization_pow,Nat.factorization_mul h2v0 hu0,
      Nat.factorization_mul (by positivity) (pow_ne_zero _ hv0)] at hh
    simp only [Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul] at hh
    have hzero : (2:ℕ).factorization p=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    rw [hzero,mul_zero,zero_add] at hh
    have hup := (Nat.squarefree_iff_factorization_le_one hu0).mp hs p
    omega

theorem odd_ancestor_even_exponent_divides_square {k e v u : ℕ}
    (h : Ancestor k (2^e*v^2*u)) (hk : Odd k) (he : 0<e) (hv : Odd v)
    (hu : Odd u) (hs : Squarefree u) : e+1 ∣ v^2 := by
  have h2 : 2∣2^e*v^2*u := ((dvd_pow_self 2 (ne_of_gt he)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  obtain ⟨m,hm,ht,⟨w,hw⟩,hd,hd'⟩ := odd_ancestor_square_divisor h hk h2
  have hv0 : v≠0 := by rw [Nat.odd_iff] at hv; omega
  have hu0 : u≠0 := by rw [Nat.odd_iff] at hu; omega
  have hv2 : ¬2∣v := by rw [Nat.odd_iff] at hv; intro h; have := Nat.dvd_iff_mod_eq_zero.mp h; omega
  have hu2 : ¬2∣u := by rw [Nat.odd_iff] at hu; intro h; have := Nat.dvd_iff_mod_eq_zero.mp h; omega
  have he2 : (2^e*v^2*u).factorization 2=e := by
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero _ hv0)) hu0,
      Nat.factorization_mul (by positivity) (pow_ne_zero _ hv0),Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hu2,Nat.factorization_pow]
    simp [Finsupp.smul_apply,Nat.factorization_eq_zero_of_not_dvd hv2]
  have hwo : Odd w := by rw [hw,Nat.odd_mul] at hm; exact hm.1
  have hww : w^2∣2^e*v^2*u := by simpa [hw,pow_two] using hd'
  have hwv := odd_square_root_dvd hwo hv hu hs hww
  rw [he2] at hd
  rw [hw, ←pow_two] at hd
  exact hd.trans (pow_dvd_pow_of_dvd hwv 2)

#print axioms odd_ancestor_even_exponent_divides_square
#print axioms squarefree_square_divisor

theorem tau_decomposition {n : ℕ} (ht : Tau n) :
    ∃ e v u : ℕ, n=2^e*v^2*u ∧ Odd v ∧ Odd u ∧ Squarefree u ∧
      u.primeFactors.card≤e ∧ n.factorization 2=e := by
  let e := n.factorization 2
  let m := n / 2^e
  have hm2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two (ne_of_gt ht.1)
  have hmo : Odd m := by rw [Nat.odd_iff]; have hh := Nat.dvd_iff_mod_eq_zero.not.mp hm2; omega
  obtain ⟨v,u,hvu,hs⟩ := exists_sq_mul_squarefree m
  have hodd : Odd (v^2*u) := hvu ▸ hmo
  obtain ⟨hv,hu⟩ := Nat.odd_mul.mp hodd
  have hvo : Odd v := by rw [pow_two,Nat.odd_mul] at hv; exact hv.1
  have heq : 2^e*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [←hvu] at heq
  have hn : n=2^e*v^2*u := by
    calc
      n = 2^e*(v^2*u) := heq.symm
      _ = _ := by ring
  have htn : Tau (2^e*v^2*u) := hn ▸ ht
  exact ⟨e,v,u,hn,hvo,hu,hs,squarefree_kernel_card_le htn hvo hu hs,rfl⟩

theorem odd_ancestor_even_decomposition {k n : ℕ} (h : Ancestor k n) (hk : Odd k) (hn : 2∣n) :
    ∃ e v u : ℕ, 0<e ∧ n=2^e*v^2*u ∧ Odd v ∧ Odd u ∧ Squarefree u ∧
      u.primeFactors.card≤e ∧ e+1 ∣ v^2 := by
  have ht := (ancestor_tau h).2
  obtain ⟨e,v,u,heq,hv,hu,hs,hc,he⟩ := tau_decomposition ht
  have hep := Nat.prime_two.factorization_pos_of_dvd (ne_of_gt ht.1) hn
  rw [he] at hep
  have heq' : Ancestor k (2^e*v^2*u) := heq ▸ h
  exact ⟨e,v,u,hep,heq,hv,hu,hs,hc,odd_ancestor_even_exponent_divides_square heq' hk hep hv hu hs⟩

#print axioms odd_ancestor_even_decomposition
end ZelinskyAncestor
