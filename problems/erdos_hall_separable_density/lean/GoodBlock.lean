module

public import problems.erdos_hall_separable_density.lean.FactorGap

@[expose] public section
open scoped BigOperators
open Finset
namespace ErdosHall
noncomputable section

def primesThrough (Y : ℕ) : Finset ℕ := (range (Y+1)).filter Nat.Prime

theorem mem_primesThrough {q Y : ℕ} : q ∈ primesThrough Y ↔ q ≤ Y ∧ q.Prime := by
  simp [primesThrough]

def cappedSmooth (n Y cap : ℕ) : ℕ :=
  ∏ q ∈ primesThrough Y, q ^ min (cap+1) (n.factorization q)

def actualSmooth (n Y : ℕ) : ℕ :=
  ∏ q ∈ primesThrough Y, q ^ n.factorization q

theorem actualSmooth_pos (n Y : ℕ) : 0 < actualSmooth n Y := by
  unfold actualSmooth
  exact Finset.prod_pos fun q hq => pow_pos (mem_primesThrough.mp hq).2.pos _

theorem smooth_factorization (n Y q : ℕ) :
    (actualSmooth n Y).factorization q =
      if q ≤ Y then n.factorization q else 0 := by
  classical
  rw [actualSmooth, Nat.factorization_prod_apply
    (fun p hp => pow_ne_zero _ (mem_primesThrough.mp hp).2.ne_zero)]
  by_cases hq : q ∈ primesThrough Y
  · rw [Finset.sum_eq_single q]
    · rw [(mem_primesThrough.mp hq).2.factorization_pow,
        Finsupp.single_eq_same, ite_eq_left (mem_primesThrough.mp hq).1]
    · intro p hp hpq
      simp [(mem_primesThrough.mp hp).2.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hpq)]
    · exact fun h => False.elim (h hq)
  · rw [Finset.sum_eq_zero]
    · by_cases hqY : q ≤ Y
      · rw [ite_eq_left hqY, Nat.factorization_eq_zero_of_not_prime _ (fun h => hq (mem_primesThrough.mpr ⟨hqY,h⟩))]
      · simp [hqY]
    · intro p hp
      have hpq : p ≠ q := fun h => hq (h ▸ hp)
      simp [(mem_primesThrough.mp hp).2.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hpq)]

theorem capped_agrees {n Y cap bound : ℕ} (hcap : bound ≤ cap)
    (hprod : cappedSmooth n Y cap ≤ bound) :
    cappedSmooth n Y cap = actualSmooth n Y := by
  classical
  unfold cappedSmooth actualSmooth at *
  apply Finset.prod_congr rfl
  intro q hq
  have hp := (mem_primesThrough.mp hq).2
  have hterm : q ^ min (cap+1) (n.factorization q) ≤ bound := by
    refine le_trans (Finset.single_le_prod (f := fun p : ℕ => p ^ min (cap+1) (n.factorization p)) (fun p hp' => ?_) hq) hprod
    exact Nat.one_le_of_lt (pow_pos (mem_primesThrough.mp hp').2.pos _)
  have he : n.factorization q ≤ cap+1 := by
    by_contra hn
    rw [min_eq_left (by omega : cap+1 ≤ n.factorization q)] at hterm
    have H : cap+1 < q^(cap+1) := by
      exact Nat.lt_of_lt_of_le (by exact Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le _)
    omega
  rw [min_eq_right he]

theorem capped_value_exact {p cap n : ℕ} (hcap : 1 ≤ cap) (h : min (cap+1) (n.factorization p)=1) :
    n.factorization p=1 := by omega

theorem capped_value_zero {p cap n : ℕ} (h : min (cap+1) (n.factorization p)=0) :
    n.factorization p=0 := by omega

theorem tau_two_exponent_one {a q r : ℕ} (ha : 0<a) (_hq : q.Prime) (_hr : r.Prime)
    (hne : q ≠ r) (h1 : a.factorization q=1) (h2 : a.factorization r=1) :
    4 ≤ tau a ∧ Even (tau a) := by
  classical
  have hqmem : q ∈ a.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hrmem : r ∈ a.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hrmem' : r ∈ a.primeFactors.erase q := Finset.mem_erase.mpr ⟨Ne.symm hne,hrmem⟩
  have H := Nat.card_divisors ha.ne'
  unfold tau
  rw [H,← Finset.mul_prod_erase _ _ hqmem, h1, ← Finset.mul_prod_erase _ _ hrmem',h2]
  let t := ∏ p ∈ (a.primeFactors.erase q).erase r, (a.factorization p+1)
  have ht : 0<t := by dsimp [t]; exact Finset.prod_pos (fun _ _ => by omega)
  change 4 ≤ 2*(2*t) ∧ Even (2*(2*t))
  constructor
  · omega
  · exact ⟨2*t,by ring⟩

theorem good_block_to_DoubleGap {n Y C cap p q r : ℕ}
    (hn : 0<n) (hY : 2≤Y) (hC : 2≤C) (hcap : Y^C≤cap)
    (hp : p.Prime) (hpLo : Y^(4*C)<p) (hpHi : p≤Y^(5*C))
    (hpOne : min (cap+1) (n.factorization p)=1)
    (hblock : ∀ l : ℕ, l.Prime → Y<l → l≤Y^(20*C) → l≠p →
      min (cap+1) (n.factorization l)=0)
    (hprod : cappedSmooth n Y cap ≤ Y^C)
    (hq : q.Prime) (hr : r.Prime) (hqr : q≠r)
    (hqY : q≤Y) (hrY : r≤Y)
    (hqOne : min (cap+1) (n.factorization q)=1)
    (hrOne : min (cap+1) (n.factorization r)=1) :
    n≤Y^(6*C) ∨ DoubleGap n := by
  classical
  let a := actualSmooth n Y
  have ha : 0<a := actualSmooth_pos _ _
  have habound : a≤Y^C := by
    rw [capped_agrees hcap hprod] at hprod
    exact hprod
  have hcp : 1≤cap := le_trans (Nat.one_le_of_lt (pow_pos (by omega : 0<Y) C)) hcap
  have hpF := capped_value_exact hcp hpOne
  have hqF := capped_value_exact hcp hqOne
  have hrF := capped_value_exact hcp hrOne
  have hYp : Y<p := lt_of_le_of_lt
    (by simpa using Nat.pow_le_pow_right (by omega : 0<Y) (show 1≤4*C by omega)) hpLo
  have haf : ∀ l, a.factorization l = if l≤Y then n.factorization l else 0 :=
    smooth_factorization n Y
  have ht := tau_two_exponent_one ha hq hr hqr
    (by rw [haf,ite_eq_left hqY,hqF]) (by rw [haf,ite_eq_left hrY,hrF])
  have hapdvd : a*p∣n := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero ha.ne' hp.ne_zero) hn.ne']
    intro l
    rw [Nat.factorization_mul ha.ne' hp.ne_zero,Finsupp.add_apply,haf,hp.factorization]
    by_cases hl : l=p
    · subst l
      simp [not_le_of_gt hYp,hpF]
    · by_cases hly : l≤Y <;> simp [Finsupp.single_eq_of_ne hl,hly]
  obtain ⟨b,hb⟩ := hapdvd
  have hbpos : 0<b := by
    by_contra h; have : b=0 := by omega
    rw [this,mul_zero] at hb; omega
  have hbF : ∀ l, n.factorization l =
      a.factorization l + p.factorization l + b.factorization l := by
    intro l
    rw [hb,Nat.factorization_mul (mul_ne_zero ha.ne' hp.ne_zero) hbpos.ne',
      Finsupp.add_apply,Nat.factorization_mul ha.ne' hp.ne_zero,Finsupp.add_apply]
  have hsmall : ∀ l : ℕ, l.Prime → l∣a → l<p := by
    intro l hl hla
    have H := hl.factorization_pos_of_dvd ha.ne' hla
    rw [haf] at H
    split at H
    · omega
    · omega
  have hlarge : ∀ l : ℕ, l.Prime → l∣b → Y^(20*C)<l := by
    intro l hl hlb
    have H := hl.factorization_pos_of_dvd hbpos.ne' hlb
    by_contra hnlarge
    have hle : l≤Y^(20*C) := by omega
    have hf := hbF l
    rw [haf,hp.factorization] at hf
    by_cases hly : l≤Y
    · rw [ite_eq_left hly] at hf
      omega
    · rw [ite_eq_right hly] at hf
      by_cases hlp : l=p
      · subst l
        simp [hpF] at hf
        omega
      · have hz := capped_value_zero (hblock l hl (by omega) hle hlp)
        rw [hz,Finsupp.single_eq_of_ne hlp] at hf
        omega
  have habp : a*p ≤ Y^(6*C) := by
    calc
      a*p ≤ Y^C*Y^(5*C) := Nat.mul_le_mul habound hpHi
      _ = Y^(6*C) := by rw [←pow_add]; congr 1; omega
  by_cases hbe : b=1
  · left; simpa [hb,hbe] using habp
  · right
    have hbn : 1<b := by omega
    let R := b.minFac
    have hR : R.Prime := Nat.minFac_prime hbe
    have hRb : R∣b := Nat.minFac_dvd b
    have hRl : Y^(20*C)<R := hlarge R hR hRb
    have hRsmall : ∀ l : ℕ, l.Prime → l∣b → R≤l :=
      fun l hl hld => Nat.minFac_le_of_dvd hl.two_le hld
    have hpa : a^3<p := by
      calc
        a^3 ≤ (Y^C)^3 := Nat.pow_le_pow_left habound _
        _ = Y^(3*C) := by rw [←pow_mul]; congr 1; omega
        _ ≤ Y^(4*C) := Nat.pow_le_pow_right (by omega) (by omega)
        _ < p := hpLo
    have hRlarge : (a*p)^3<R := by
      calc
        (a*p)^3 ≤ (Y^(6*C))^3 := Nat.pow_le_pow_left habp _
        _ = Y^(18*C) := by rw [←pow_mul]; congr 1; omega
        _ ≤ Y^(20*C) := Nat.pow_le_pow_right (by omega) (by omega)
        _ < R := hRl
    rw [hb]
    exact doubleGap_of_factorization ha hbpos hp hR hRb hsmall hRsmall hpa hRlarge ht.1 ht.2

#print axioms good_block_to_DoubleGap
end
end ErdosHall

