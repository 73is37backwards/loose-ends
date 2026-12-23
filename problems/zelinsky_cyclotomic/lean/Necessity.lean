module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Tactic

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Polynomial
namespace TauCyclotomic

theorem modEq_one_of_prime_factors (d M : ℕ) (hd : d ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ d → 1 ≡ q [MOD M]) :
    1 ≡ d [MOD M] := by
  induction d using Nat.recOnMul with
  | zero => contradiction
  | one => rfl
  | prime q hq => exact h q hq (dvd_refl q)
  | mul a b iha ihb =>
    have ha : a ≠ 0 := by intro h0; simp [h0] at hd
    have hb : b ≠ 0 := by intro h0; simp [h0] at hd
    simpa using (iha ha (fun q hp hqa => h q hp (dvd_mul_of_dvd_left hqa b))).mul
      (ihb hb (fun q hp hqb => h q hp (dvd_mul_of_dvd_right hqb a)))

theorem exists_power_of_tau_prime_congruence (n M : ℕ) (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n.divisors.card → M ∣ q - 1) :
    ∃ u : ℕ, n = u ^ M := by
  classical
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : M ∣ n.factorization p := by
    have hdiv : n.factorization p + 1 ∣ n.divisors.card := by
      rw [Nat.card_divisors hn]
      exact Finset.dvd_prod_of_mem _ hp
    have hc := modEq_one_of_prime_factors (n.factorization p + 1) M (by omega)
      (fun q hq hqd => (Nat.modEq_iff_dvd' hq.one_le).mpr (h q hq (hqd.trans hdiv)))
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_left 1 (n.factorization p))).mp hc
  choose e heq using fun (p : n.primeFactors) => he p p.property
  refine ⟨∏ p : n.primeFactors, (p : ℕ) ^ e p, ?_⟩
  rw [← Finset.prod_pow]
  apply (Nat.prod_primeFactors_coe_pow_factorization hn).trans
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, heq p, mul_comm]

/-- If every prime dividing the divisor count forces the residue order of n to
    be divisible by the same prime, n must be 1. -/
theorem order_obstruction (n ℓ : ℕ) (hn : n ≠ 0) (hℓ : ℓ.Prime)
    (h : ∀ q : ℕ, q.Prime → q ∣ n.divisors.card →
      (n : ZMod q) ≠ 0 ∧ ℓ ∣ orderOf (n : ZMod q)) : n = 1 := by
  by_contra hn1
  have hd1 : n.divisors.card ≠ 1 := fun hd => hn1 ((Nat.divisors_card_eq_one_iff n).mp hd)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
  have allpowers (k : ℕ) : ∀ r : ℕ, r.Prime → r ∣ n.divisors.card → ℓ ^ k ∣ r - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro r hr hrd
      let _ : Fact r.Prime := ⟨hr⟩
      obtain ⟨u, hu⟩ := exists_power_of_tau_prime_congruence n (ℓ ^ k) hn ih
      obtain ⟨d, hd⟩ := ih r hr hrd
      have hnr := h r hr hrd
      have huz : (u : ZMod r) ≠ 0 := by
        intro hz
        apply hnr.1
        rw [hu, Nat.cast_pow, hz, zero_pow (pow_ne_zero _ hℓ.ne_zero)]
      have hp : (n : ZMod r) ^ d = 1 := by
        rw [hu, Nat.cast_pow, ← pow_mul, ← hd]
        exact ZMod.pow_card_sub_one_eq_one huz
      have hld := hnr.2.trans ((orderOf_dvd_iff_pow_eq_one).2 hp)
      obtain ⟨v, hv⟩ := hld
      refine ⟨v, ?_⟩
      rw [hd, hv, pow_succ, mul_assoc]
  have hb := allpowers q q hq hqd
  have hh : q ≤ ℓ ^ q := by
    have := Nat.lt_pow_self hℓ.one_lt (n := q)
    omega
  have hqgt := hq.one_lt
  have := Nat.le_of_dvd (by omega : 0 < q - 1) hb
  omega

theorem rootOrder (n m q ℓ t : ℕ) (hq : q.Prime) (hℓ : ℓ.Prime) (ht : t.Prime)
    (hℓm : ℓ ∣ m) (htm : t ∣ m) (hlt : ℓ < t) (hm : m ≠ 0)
    (hr : (cyclotomic m (ZMod q)).IsRoot (n : ZMod q)) :
    (n : ZMod q) ≠ 0 ∧ ℓ ∣ orderOf (n : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, s, hqs, hms⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm q hq.ne_one
  have hs : s ≠ 0 := by intro h0; apply hm; simpa [h0] using hms
  let _ : NeZero (s : ZMod q) := ⟨fun h0 => hqs ((ZMod.natCast_eq_zero_iff s q).mp h0)⟩
  have hroot : IsPrimitiveRoot (n : ZMod q) s := by
    apply (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := a) (p := q)).mp
    rwa [← hms]
  have hnz := hroot.ne_zero hs
  have hsd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [← hroot.eq_orderOf] at hsd
  have hneq : q ≠ ℓ := by
    intro he
    have htd : t ∣ s := by
      rw [hms] at htm
      rcases ht.dvd_mul.mp htm with hpow | hgood
      · have := Nat.prime_eq_prime_of_dvd_pow ht hq hpow
        omega
      · exact hgood
    have hqgt := hq.one_lt
    have := Nat.le_of_dvd (by omega : 0 < q - 1) (htd.trans hsd)
    omega
  refine ⟨hnz, ?_⟩
  rw [← hroot.eq_orderOf]
  rw [hms] at hℓm
  rcases hℓ.dvd_mul.mp hℓm with hp | hp
  · exact (hneq (Nat.prime_eq_prime_of_dvd_pow hℓ hq hp).symm).elim
  · exact hp

theorem only_one (n m ℓ t : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hℓ : ℓ.Prime) (ht : t.Prime) (hℓm : ℓ ∣ m) (htm : t ∣ m) (hlt : ℓ < t)
    (h : (n.divisors.card : ℤ) ∣ (cyclotomic m ℤ).eval (n : ℤ)) : n = 1 := by
  apply order_obstruction n ℓ hn hℓ
  intro q hq hqd
  let _ : Fact q.Prime := ⟨hq⟩
  have hz : (q : ℤ) ∣ (cyclotomic m ℤ).eval (n : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hqd).trans h
  have hroot : (cyclotomic m (ZMod q)).IsRoot (n : ZMod q) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot.def, Polynomial.eval_map]
    have he := Polynomial.eval₂_at_apply (p := cyclotomic m ℤ) (Int.castRingHom (ZMod q)) (n : ℤ)
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hz
    have he0 := he.trans hz0
    simpa using he0
  exact rootOrder n m q ℓ t hq hℓ ht hℓm htm hlt hm hroot

def Solves (m n : ℕ) : Prop :=
  0 < n ∧ (n.divisors.card : ℤ) ∣ (cyclotomic m ℤ).eval (n : ℤ)

theorem cyclotomic_only_one {n m : ℕ} (hm : 0 < m)
    (hcard : 1 < m.primeFactors.card) : Solves m n ↔ n = 1 := by
  constructor
  · intro hn
    obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp hcard
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact only_one n m p q hn.1.ne' hm.ne' hp' hq' hpd hqd hlt hn.2
    · exact only_one n m q p hn.1.ne' hm.ne' hq' hp' hqd hpd hgt hn.2
  · rintro rfl
    simp [Solves]

theorem quadratic_only_one {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℤ) ∣ ((n : ℤ) ^ 2 - n + 1) ↔ n = 1 := by
  have hc : 1 < (6 : ℕ).primeFactors.card := by
    apply Finset.one_lt_card_iff.mpr
    exact ⟨2, 3, Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩,
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩, by decide⟩
  have h := cyclotomic_only_one (m := 6) (n := n) (by decide) hc
  simpa [Solves, hn, Polynomial.cyclotomic_six] using h

theorem prime_pow_value {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) :
    Solves (p ^ (k + 1)) (r ^ (p - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < r ^ (p - 1) := pow_pos hr.pos _
  have htau : (r ^ (p - 1)).divisors.card = p := by
    have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := p - 1) hr
    simpa [ArithmeticFunction.sigma_zero_apply, Nat.sub_add_cancel hp.one_le] using h
  refine ⟨hpos, ?_⟩
  rw [htau, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd).symm
  have hpow : ((r ^ (p - 1) : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_pow]
    exact ZMod.pow_card_sub_one_eq_one hr0
  have he := Polynomial.eval₂_at_apply (p := cyclotomic (p ^ (k+1)) ℤ)
    (Int.castRingHom (ZMod p)) ((r ^ (p-1) : ℕ) : ℤ)
  have he' : (cyclotomic (p ^ (k+1)) (ZMod p)).eval ((r ^ (p-1) : ℕ) : ZMod p)
      = (((cyclotomic (p ^ (k+1)) ℤ).eval ((r ^ (p-1) : ℕ) : ℤ) : ℤ) : ZMod p) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.eval_map]
    simpa using he
  rw [← he', hpow, Polynomial.eval_one_cyclotomic_prime_pow]
  simp

theorem infinite_prime_pow {p k : ℕ} (hp : p.Prime) :
    {n : ℕ | Solves (p ^ (k + 1)) n}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨r, hrB, hr⟩ := Nat.exists_infinite_primes (max B p + 1)
  have hBr : B < r := by omega
  have hpr : p < r := by omega
  refine ⟨r ^ (p - 1), prime_pow_value hp hr (ne_of_gt hpr), ?_⟩
  have hle : r ≤ r ^ (p - 1) := Nat.le_pow (by have := hp.one_lt; omega)
  omega

theorem infinite_one : {n : ℕ | Solves 1 n}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨r, hrB, hr⟩ := Nat.exists_infinite_primes (max B 2 + 1)
  refine ⟨r, ⟨hr.pos, ?_⟩, by omega⟩
  have hcard : r.divisors.card = 2 := by
    simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hr
  rw [hcard, Polynomial.cyclotomic_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_ofNat]
  obtain ⟨c, hc⟩ := hr.odd_of_ne_two (by omega)
  omega

theorem classification {m : ℕ} (hm : 0 < m) :
    {n : ℕ | Solves m n}.Infinite ↔ m = 1 ∨ IsPrimePow m := by
  constructor
  · intro hinf
    by_contra hno
    push Not at hno
    have hh := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ m)).mp hno.2
    have heq : {n : ℕ | Solves m n} = {1} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact cyclotomic_only_one hm hh.one_lt_card
    rw [heq] at hinf
    exact hinf (Set.finite_singleton 1)
  · rintro (rfl | hp)
    · exact infinite_one
    · obtain ⟨p, k, hp', hk, rfl⟩ := ((isPrimePow_nat_iff m).mp hp)
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact infinite_prime_pow hp'

/-- Literal negation of the universal polynomial assertion in Zelinsky's
Theorem 54 (with positive integers as its domain). -/
theorem zelinsky_theorem_54_false :
    ¬ ∀ Q : ℤ[X], {n : ℕ | 0 < n ∧ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)}.Infinite := by
  intro h
  have hh := h (X ^ 2 - X + 1)
  have heq : {n : ℕ | 0 < n ∧
      (n.divisors.card : ℤ) ∣ (X ^ 2 - X + 1 : ℤ[X]).eval (n : ℤ)} = {1} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · exact fun hn => (quadratic_only_one hn.1).mp hn.2
    · rintro rfl
      simp
  rw [heq] at hh
  exact hh (Set.finite_singleton 1)

end TauCyclotomic

namespace TauCyclotomic

open scoped BigOperators
open Polynomial

variable {ι : Type*}

noncomputable def ProductValue (S : Finset ι) (m : ι → ℕ) (n : ℕ) : ℤ :=
  ∏ i ∈ S, (cyclotomic (m i) ℤ).eval (n : ℤ)

theorem product_prime_root {S : Finset ι} {m : ι → ℕ} {n q : ℕ}
    (hq : q.Prime) (hqd : (q : ℤ) ∣ ProductValue S m n) :
    ∃ i ∈ S, (cyclotomic (m i) (ZMod q)).IsRoot (n : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd
  change (Int.castRingHom (ZMod q)) (ProductValue S m n) = 0 at hz0
  rw [ProductValue, map_prod] at hz0
  obtain ⟨i, hi, he⟩ := Finset.prod_eq_zero_iff.mp hz0
  refine ⟨i, hi, ?_⟩
  rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot.def, Polynomial.eval_map]
  have he' := Polynomial.eval₂_at_apply (p := cyclotomic (m i) ℤ) (Int.castRingHom (ZMod q)) (n : ℤ)
  simpa using he'.trans he

theorem root_data {n m q : ℕ} (hq : q.Prime) (hm : m ≠ 0)
    (hr : (cyclotomic m (ZMod q)).IsRoot (n : ZMod q)) :
    ∃ a s : ℕ, m = q ^ a * s ∧ ¬ q ∣ s ∧ s ≠ 0 ∧
      (n : ZMod q) ≠ 0 ∧ orderOf (n : ZMod q) = s := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, s, hqs, hms⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm q hq.ne_one
  have hs : s ≠ 0 := by intro h0; apply hm; simpa [h0] using hms
  let _ : NeZero (s : ZMod q) := ⟨fun h0 => hqs ((ZMod.natCast_eq_zero_iff s q).mp h0)⟩
  have hroot : IsPrimitiveRoot (n : ZMod q) s := by
    apply (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := a) (p := q)).mp
    rwa [← hms]
  exact ⟨a, s, hms, hqs, hs, hroot.ne_zero hs, hroot.eq_orderOf.symm⟩

theorem mixed_root_order {n m q : ℕ} (hq : q.Prime) (hm : m ≠ 0)
    (hmix : 1 < m.primeFactors.card)
    (hr : (cyclotomic m (ZMod q)).IsRoot (n : ZMod q)) :
    ∃ l : ℕ, l.Prime ∧ (n : ZMod q) ≠ 0 ∧ l ∣ orderOf (n : ZMod q) := by
  obtain ⟨p, t, hp, ht, hpt⟩ := Finset.one_lt_card_iff.mp hmix
  have hp' := Nat.prime_of_mem_primeFactors hp
  have ht' := Nat.prime_of_mem_primeFactors ht
  have hpm := Nat.dvd_of_mem_primeFactors hp
  have htm := Nat.dvd_of_mem_primeFactors ht
  rcases lt_or_gt_of_ne hpt with hlt | hgt
  · exact ⟨p, hp', rootOrder n m q p t hq hp' ht' hpm htm hlt hm hr⟩
  · exact ⟨t, ht', rootOrder n m q t p hq ht' hp' htm hpm hgt hm hr⟩

theorem product_tau_odd {S : Finset ι} {m : ι → ℕ} {n : ℕ}
    (hm : ∀ i ∈ S, m i ≠ 0) (hmix : ∀ i ∈ S, 1 < (m i).primeFactors.card)
    (hd : (n.divisors.card : ℤ) ∣ ProductValue S m n) : ¬ 2 ∣ n.divisors.card := by
  intro h2
  have h2' : (2 : ℤ) ∣ ProductValue S m n := (Int.natCast_dvd_natCast.mpr h2).trans hd
  obtain ⟨i, hi, hr⟩ := product_prime_root (q := 2) Nat.prime_two h2'
  obtain ⟨l, hl, hnz, hld⟩ := mixed_root_order Nat.prime_two (hm i hi) (hmix i hi) hr
  have h1 : l ∣ 1 := hld.trans (ZMod.orderOf_dvd_card_sub_one hnz)
  exact hl.not_dvd_one h1

theorem product_is_square {S : Finset ι} {m : ι → ℕ} {n : ℕ} (hn : n ≠ 0)
    (hm : ∀ i ∈ S, m i ≠ 0) (hmix : ∀ i ∈ S, 1 < (m i).primeFactors.card)
    (hd : (n.divisors.card : ℤ) ∣ ProductValue S m n) : ∃ u : ℕ, n = u^2 := by
  apply exists_power_of_tau_prime_congruence n 2 hn
  intro q hq hqd
  have hq2 : q ≠ 2 := by intro he; subst q; exact product_tau_odd hm hmix hd hqd
  obtain ⟨c, hc⟩ := hq.odd_of_ne_two hq2
  omega

theorem product_common_prime_exception {S : Finset ι} {m : ι → ℕ} {n p : ℕ}
    (hn : 1 < n) (hp : p.Prime) (hpm : ∀ i ∈ S, p ∣ m i)
    (hm : ∀ i ∈ S, m i ≠ 0)
    (hd : (n.divisors.card : ℤ) ∣ ProductValue S m n) :
    p ∣ n.divisors.card := by
  by_contra hpnd
  have h1 := order_obstruction n p (by omega) hp (fun q hq hqd => by
    have hqne : q ≠ p := by intro he; subst q; contradiction
    have hq' := (Int.natCast_dvd_natCast.mpr hqd).trans hd
    obtain ⟨i, hi, hr⟩ := product_prime_root hq hq'
    obtain ⟨a, s, hms, hqs, hs, hnz, hord⟩ := root_data hq (hm i hi) hr
    refine ⟨hnz, ?_⟩
    rw [hord]
    have hpmi := hpm i hi
    rw [hms] at hpmi
    rcases hp.dvd_mul.mp hpmi with hpow | hgood
    · exact (hqne (Nat.prime_eq_prime_of_dvd_pow hp hq hpow).symm).elim
    · exact hgood)
  omega

theorem product_no_two_common_primes {S : Finset ι} {m : ι → ℕ} {n p t : ℕ}
    (hn : 1 < n) (hp : p.Prime) (ht : t.Prime) (hlt : p < t)
    (hpm : ∀ i ∈ S, p ∣ m i) (htm : ∀ i ∈ S, t ∣ m i)
    (hm : ∀ i ∈ S, m i ≠ 0)
    (hd : (n.divisors.card : ℤ) ∣ ProductValue S m n) : False := by
  have h1 := order_obstruction n p (by omega) hp (fun q hq hqd => by
    have hq' := (Int.natCast_dvd_natCast.mpr hqd).trans hd
    obtain ⟨i, hi, hr⟩ := product_prime_root hq hq'
    exact rootOrder n (m i) q p t hq hp ht (hpm i hi) (htm i hi) hlt (hm i hi) hr)
  omega

theorem product_gcd_prime_order {S : Finset ι} {m : ι → ℕ} {n p : ℕ}
    (hn : 1 < n) (hp : p.Prime) (hpm : ∀ i ∈ S, p ∣ m i)
    (hm : ∀ i ∈ S, m i ≠ 0) (hmix : ∀ i ∈ S, 1 < (m i).primeFactors.card)
    (hd : (n.divisors.card : ℤ) ∣ ProductValue S m n) :
    Odd p ∧ ∃ i ∈ S, ∃ a s : ℕ, m i = p ^ a * s ∧ ¬ p ∣ s ∧ s ∣ (p - 1) / 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpd := product_common_prime_exception hn hp hpm hm hd
  have hpne : p ≠ 2 := by intro he; subst p; exact product_tau_odd hm hmix hd hpd
  have hodd := hp.odd_of_ne_two hpne
  have h2' : 2 ∣ p - 1 := by obtain ⟨c, hc⟩ := hodd; omega
  obtain ⟨i, hi, hr⟩ := product_prime_root hp ((Int.natCast_dvd_natCast.mpr hpd).trans hd)
  obtain ⟨a, s, hms, hps, hs, hnz, hord⟩ := root_data hp (hm i hi) hr
  refine ⟨hp.odd_of_ne_two hpne, i, hi, a, s, hms, hps, ?_⟩
  obtain ⟨u, hu⟩ := product_is_square (by omega) hm hmix hd
  have huz : (u : ZMod p) ≠ 0 := by intro hz; apply hnz; rw [hu, Nat.cast_pow, hz]; simp
  have hp1 : (n : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [hu, Nat.cast_pow, ← pow_mul]
    rw [show 2 * ((p-1)/2) = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one huz
  simpa [hord] using (orderOf_dvd_iff_pow_eq_one).mpr hp1

/-- Necessary condition of the mixed-index product classification. Finset indices may repeat values under m. -/
theorem product_necessary {S : Finset ι} {m : ι → ℕ} {n : ℕ}
    (hne : S.Nonempty) (hm : ∀ i ∈ S, m i ≠ 0)
    (hmix : ∀ i ∈ S, 1 < (m i).primeFactors.card)
    (hn : 1 < n) (hd : (n.divisors.card : ℤ) ∣ ProductValue S m n) :
    S.gcd m = 1 ∨ ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ S.gcd m = p ^ k ∧
      ∃ i ∈ S, ∃ a s : ℕ, m i = p ^ a * s ∧ ¬ p ∣ s ∧ s ∣ (p - 1) / 2 := by
  classical
  have hg0 : S.gcd m ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    exact Finset.gcd_ne_zero_iff.mpr ⟨i, hi, hm i hi⟩
  by_cases hg1 : S.gcd m = 1
  · exact Or.inl hg1
  have hgpp : IsPrimePow (S.gcd m) := by
    by_contra hno
    have hh := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ S.gcd m)).mp hno
    obtain ⟨p, t, hp, ht, hpt⟩ := Finset.one_lt_card_iff.mp hh.one_lt_card
    have hp' := Nat.prime_of_mem_primeFactors hp
    have ht' := Nat.prime_of_mem_primeFactors ht
    have hpm : ∀ i ∈ S, p ∣ m i := Finset.dvd_gcd_iff.mp (Nat.dvd_of_mem_primeFactors hp)
    have htm : ∀ i ∈ S, t ∣ m i := Finset.dvd_gcd_iff.mp (Nat.dvd_of_mem_primeFactors ht)
    rcases lt_or_gt_of_ne hpt with hlt | hgt
    · exact product_no_two_common_primes hn hp' ht' hlt hpm htm hm hd
    · exact product_no_two_common_primes hn ht' hp' hgt htm hpm hm hd
  obtain ⟨p, k, hp, hk, hg⟩ := (isPrimePow_nat_iff (S.gcd m)).mp hgpp
  have hpm : ∀ i ∈ S, p ∣ m i := Finset.dvd_gcd_iff.mp (hg ▸ dvd_pow_self p hk.ne')
  obtain ⟨hodd, hgood⟩ := product_gcd_prime_order hn hp hpm hm hmix hd
  exact Or.inr ⟨p, k, hp, hodd, hk, hg.symm, hgood⟩

end TauCyclotomic

namespace TauCyclotomic

variable {ι : Type*}

theorem ProductValue_eq_eval (S : Finset ι) (m : ι → ℕ) (n : ℕ) :
    ProductValue S m n = (∏ i ∈ S, cyclotomic (m i) ℤ).eval (n : ℤ) := by
  simp [ProductValue, Polynomial.eval_prod]

theorem cofactor_eq_div_primePow {m p a s : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hms : m = p ^ a * s) (hps : ¬ p ∣ s) :
    m / p ^ m.factorization p = s := by
  have hs : s ≠ 0 := by intro hz; apply hm; simp [hms, hz]
  have ha : m.factorization p = a := by
    rw [hms, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hs, Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hps]
    simp
  rw [ha, hms, mul_comm, Nat.mul_div_cancel _ (pow_pos hp.pos _)]

/-- The literal statement with the p-free part expressed by division and factorization. -/
theorem product_necessary_explicit {S : Finset ι} {m : ι → ℕ}
    (hne : S.Nonempty) (hm : ∀ i ∈ S, 0 < m i)
    (hmix : ∀ i ∈ S, 1 < (m i).primeFactors.card)
    (h : ∃ n : ℕ, 1 < n ∧ (n.divisors.card : ℤ) ∣ (∏ i ∈ S, cyclotomic (m i) ℤ).eval (n : ℤ)) :
    S.gcd m = 1 ∨ ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ S.gcd m = p ^ k ∧
      ∃ i ∈ S, m i / p ^ (m i).factorization p ∣ (p - 1) / 2 := by
  obtain ⟨n, hn, hd⟩ := h
  rw [← ProductValue_eq_eval] at hd
  rcases product_necessary hne (fun i hi => (hm i hi).ne') hmix hn hd with h1 | hgood
  · exact Or.inl h1
  · obtain ⟨p, k, hp, ho, hk, hg, i, hi, a, s, hms, hps, hs⟩ := hgood
    refine Or.inr ⟨p, k, hp, ho, hk, hg, i, hi, ?_⟩
    rw [cofactor_eq_div_primePow (hm i hi).ne' hp hms hps]
    exact hs

end TauCyclotomic

namespace TauCyclotomic

noncomputable def MuttikaQ : ℤ[X] := cyclotomic 292 ℤ * cyclotomic 365 ℤ

theorem MuttikaQ_eval (n : ℕ) : ProductValue ({292,365} : Finset ℕ) id n = MuttikaQ.eval (n : ℤ) := by
  simp [ProductValue, MuttikaQ, Polynomial.eval_mul]

theorem MuttikaQ_0_1 : MuttikaQ.eval 0 = 1 ∧ MuttikaQ.eval 1 = 1 := by
  have h292 : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 292 := by
    intro p hp k he
    have h2 : 2 ∣ p ^ k := by rw [he]; decide
    have h73 : 73 ∣ p ^ k := by rw [he]; decide
    have he2 := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp h2
    have he73 := Nat.prime_eq_prime_of_dvd_pow (by decide : Nat.Prime 73) hp h73
    omega
  have h365 : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 365 := by
    intro p hp k he
    have h5 : 5 ∣ p ^ k := by rw [he]; decide
    have h73 : 73 ∣ p ^ k := by rw [he]; decide
    have he5 := Nat.prime_eq_prime_of_dvd_pow (by decide : Nat.Prime 5) hp h5
    have he73 := Nat.prime_eq_prime_of_dvd_pow (by decide : Nat.Prime 73) hp h73
    omega
  constructor
  · simp [MuttikaQ, Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.cyclotomic_coeff_zero ℤ (by decide : 1 < 292),
      Polynomial.cyclotomic_coeff_zero ℤ (by decide : 1 < 365)]
  · simp [MuttikaQ, Polynomial.eval_mul, Polynomial.eval_one_cyclotomic_not_prime_pow h292,
      Polynomial.eval_one_cyclotomic_not_prime_pow h365]

theorem MuttikaQ_order73 {n : ℕ} (hn : 1 < n) (hd : (n.divisors.card : ℤ) ∣ MuttikaQ.eval (n : ℤ)) :
    orderOf (n : ZMod 73) = 4 ∨ orderOf (n : ZMod 73) = 5 := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  rw [← MuttikaQ_eval] at hd
  have hp := product_common_prime_exception hn (by decide : Nat.Prime 73)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> decide)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> decide) hd
  obtain ⟨i, hi, hr⟩ := product_prime_root (q := 73) (by decide)
    ((Int.natCast_dvd_natCast.mpr hp).trans hd)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · let _ : NeZero ((4 : ℕ) : ZMod 73) := ⟨by decide⟩
    have hprim : IsPrimitiveRoot (n : ZMod 73) 4 :=
      (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := 1) (p := 73)).mp hr
    exact Or.inl hprim.eq_orderOf.symm
  · let _ : NeZero ((5 : ℕ) : ZMod 73) := ⟨by decide⟩
    have hprim : IsPrimitiveRoot (n : ZMod 73) 5 :=
      (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := 1) (p := 73)).mp hr
    exact Or.inr hprim.eq_orderOf.symm

theorem MuttikaQ_no_powers23 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hbe : Even b) :
    ¬ ((2 ^ a * 3 ^ b : ℕ).divisors.card : ℤ) ∣ MuttikaQ.eval ((2 ^ a * 3 ^ b : ℕ) : ℤ) := by
  intro hd
  have hn : 1 < (2 ^ a * 3 ^ b : ℕ) := by
    have h2 : 1 < 2 ^ a := one_lt_pow₀ (by decide : 1 < (2:ℕ)) ha.ne'
    have h3 : 1 < 3 ^ b := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hb.ne'
    nlinarith
  obtain ⟨c, hc⟩ := hbe
  have hpow : ((2 ^ a * 3 ^ b : ℕ) : ZMod 73) ^ 18 = 1 := by
    push_cast
    rw [mul_pow, pow_right_comm (2 : ZMod 73) a 18, show (2 : ZMod 73)^18 = 1 by decide, one_pow, one_mul]
    rw [hc, ← two_mul, pow_mul, pow_right_comm ((3 : ZMod 73)^2) c 18, ← pow_mul (3 : ZMod 73) 2 18]
    rw [show (3 : ZMod 73)^ (2 * 18) = 1 by decide, one_pow]
  have horder := (orderOf_dvd_iff_pow_eq_one).mpr hpow
  rcases MuttikaQ_order73 hn hd with h4 | h5
  · rw [h4] at horder; omega
  · rw [h5] at horder; omega

end TauCyclotomic

namespace TauCyclotomic

theorem root_int_dvd {n m q : ℕ} (hr : (cyclotomic m (ZMod q)).IsRoot (n : ZMod q)) :
    (q : ℤ) ∣ (cyclotomic m ℤ).eval (n : ℤ) := by
  rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot.def, Polynomial.eval_map] at hr
  have he := Polynomial.eval₂_at_apply (p := cyclotomic m ℤ) (Int.castRingHom (ZMod q)) (n : ℤ)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  exact he.symm.trans (by simpa using hr)

def MuttikaWitness : ℕ := 3^72 * 5^6570

theorem MuttikaWitness_pos : 1 < MuttikaWitness := by
  have ha : 1 < (3:ℕ)^72 := one_lt_pow₀ (by decide) (by decide)
  have hb : 1 < (5:ℕ)^6570 := one_lt_pow₀ (by decide) (by decide)
  unfold MuttikaWitness
  exact one_lt_mul_of_lt_of_le ha hb.le

theorem MuttikaWitness_tau : MuttikaWitness.divisors.card = 73 * 6571 := by
  unfold MuttikaWitness
  rw [Nat.Coprime.card_divisors_mul (Nat.coprime_pow_primes _ _ (by decide : Nat.Prime 3) (by decide : Nat.Prime 5) (by decide))]
  have ha := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 72) (by decide : Nat.Prime 3)
  have hb := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 6570) (by decide : Nat.Prime 5)
  rw [ArithmeticFunction.sigma_zero_apply] at ha hb
  rw [ha, hb]

theorem MuttikaWitness_dvd : (MuttikaWitness.divisors.card : ℤ) ∣ MuttikaQ.eval (MuttikaWitness : ℤ) := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 6571) := ⟨by norm_num⟩
  have hres73 : (MuttikaWitness : ZMod 73) = 27 := by
    simp only [MuttikaWitness, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    decide
  have hres6571 : (MuttikaWitness : ZMod 6571) = 1064 := by
    simp only [MuttikaWitness, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    decide
  have hord73 : orderOf (27 : ZMod 73) = 4 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    intro p hp hpd
    have he := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (show p ∣ 2^2 by exact hpd)
    subst p
    decide
  have hord6571 : orderOf (1064 : ZMod 6571) = 365 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    intro p hp hpd
    rcases hp.dvd_mul.mp (show p ∣ 5*73 by exact hpd) with h5 | h73
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
      subst p
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 73)).mp h73
      subst p
      decide
  have hprim73 : IsPrimitiveRoot (MuttikaWitness : ZMod 73) 4 := by
    rw [hres73, ← hord73]
    exact IsPrimitiveRoot.orderOf _
  have hprim6571 : IsPrimitiveRoot (MuttikaWitness : ZMod 6571) 365 := by
    rw [hres6571, ← hord6571]
    exact IsPrimitiveRoot.orderOf _
  let _ : NeZero ((4 : ℕ) : ZMod 73) := ⟨by decide⟩
  let _ : NeZero ((365 : ℕ) : ZMod 6571) := ⟨by decide⟩
  have hroot73 : (cyclotomic 292 (ZMod 73)).IsRoot (MuttikaWitness : ZMod 73) :=
    (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := 1) (p := 73)).mpr hprim73
  have hroot6571 : (cyclotomic 365 (ZMod 6571)).IsRoot (MuttikaWitness : ZMod 6571) :=
    Polynomial.isRoot_cyclotomic_iff.mpr hprim6571
  have ha := root_int_dvd hroot73
  have hb := root_int_dvd hroot6571
  have hc : IsCoprime (73 : ℤ) (6571 : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    decide
  rw [MuttikaWitness_tau, Nat.cast_mul, MuttikaQ, Polynomial.eval_mul]
  exact hc.mul_dvd (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

/-- The nonconstant witness refuting Muttika's Hypothesis 2.1, in its exact domain. -/
theorem muttika_hypothesis_2_1_false :
    ¬ ∀ Q : ℤ[X], |Q.eval 0 * Q.eval 1| = 1 →
      (∃ n : ℕ, 1 < n ∧ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)) →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Even a ∧ Even b ∧
        ((2^a * 3^b : ℕ).divisors.card : ℤ) ∣ Q.eval ((2^a * 3^b : ℕ) : ℤ) := by
  intro h
  have hQ : |MuttikaQ.eval 0 * MuttikaQ.eval 1| = 1 := by simp [MuttikaQ_0_1.1, MuttikaQ_0_1.2]
  obtain ⟨a, b, ha, hb, hae, hbe, hd⟩ := h MuttikaQ hQ ⟨MuttikaWitness, MuttikaWitness_pos, MuttikaWitness_dvd⟩
  exact MuttikaQ_no_powers23 ha hb hbe hd

/-- Hypothesis 2.2, interpreting the printed 'kujulx' as the ordinary word 'kujul'. -/
theorem muttika_hypothesis_2_2_false :
    ¬ ∀ Q : ℤ[X], |Q.eval 0 * Q.eval 1| = 1 →
      (∃ n : ℕ, 1 < n ∧ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 3 < q ∧ p ≠ q ∧
        ((2^(p-1) * 3^(q-1) : ℕ).divisors.card : ℤ) ∣ Q.eval ((2^(p-1) * 3^(q-1) : ℕ) : ℤ) := by
  intro h
  have hQ : |MuttikaQ.eval 0 * MuttikaQ.eval 1| = 1 := by simp [MuttikaQ_0_1.1, MuttikaQ_0_1.2]
  obtain ⟨p, q, hp, hq, hp3, hq3, hpq, hd⟩ := h MuttikaQ hQ ⟨MuttikaWitness, MuttikaWitness_pos, MuttikaWitness_dvd⟩
  have hbe : Even (q-1) := by obtain ⟨c, hc⟩ := hq.odd_of_ne_two (by omega); exact ⟨c, by omega⟩
  exact MuttikaQ_no_powers23 (by omega) (by omega) hbe hd

end TauCyclotomic

