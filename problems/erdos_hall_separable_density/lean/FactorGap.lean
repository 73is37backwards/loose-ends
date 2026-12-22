module

public import problems.erdos_hall_separable_density.lean.Alternation
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Finset
namespace ErdosHall
noncomputable section


def DivisorGap (n y z : ℕ) : Prop :=
  1 < y ∧ y < z ∧ y ∣ n ∧ z ∣ n ∧ ∀ d, d ∣ n → ¬ (y < d ∧ d < z)

def DoubleGap (n : ℕ) : Prop :=
  ∃ a p R : ℕ, DivisorGap n a p ∧ DivisorGap n (a*p) R ∧
    a^3 < p ∧ (a*p)^3 < R ∧
    4 ≤ countLe n a ∧ Even (countLe n a) ∧
    countLe n (a*p) = 2*countLe n a ∧ Even (tau n)

theorem dvd_left_of_small {x y d K : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hd : d ∣ x*y) (hdK : d < K)
    (hlarge : ∀ q : ℕ, q.Prime → q∣y → K≤q) : d∣x := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
  rw [← Nat.factorization_le_iff_dvd hdpos.ne' hx.ne']
  have H := (Nat.factorization_le_iff_dvd hdpos.ne' (mul_ne_zero hx.ne' hy.ne')).mpr hd
  intro q
  have Hq := H q
  rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply] at Hq
  by_cases hqd : d < q
  · simp [Nat.factorization_eq_zero_of_lt hqd]
  by_cases hqp : q.Prime
  · have hnot : ¬q∣y := by
      intro hq
      have := hlarge q hqp hq
      omega
    simpa [Nat.factorization_eq_zero_of_not_dvd hnot] using Hq
  · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]

theorem countLe_mul_of_large_factors {x y K : ℕ} (hx : 0<x) (hy : 0<y)
    (hxK : x<K) (hlarge : ∀ q : ℕ, q.Prime → q∣y → K≤q) :
    countLe (x*y) x = tau x := by
  classical
  unfold countLe tau
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,hdy⟩
    exact ⟨dvd_left_of_small hx hy hd (lt_of_le_of_lt hdy hxK) hlarge,hx.ne'⟩
  · rintro ⟨hd,_⟩
    exact ⟨⟨dvd_trans hd (Nat.dvd_mul_right x y), by positivity⟩, Nat.le_of_dvd hx hd⟩

theorem divisorGap_mul_of_large_factors {x y K : ℕ} (hx : 1<x) (hy : 0<y)
    (hxK : x<K) (hK : K∣y) (hlarge : ∀ q : ℕ, q.Prime → q∣y → K≤q) :
    DivisorGap (x*y) x K := by
  refine ⟨hx,hxK,Nat.dvd_mul_right x y,dvd_trans hK (Nat.dvd_mul_left y x),?_⟩
  intro d hd h
  have H := dvd_left_of_small (by omega : 0<x) hy hd h.2 hlarge
  exact (not_lt_of_ge (Nat.le_of_dvd (by omega : 0<x) H)) h.1

theorem doubleGap_of_factorization {a p b R : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (_hR : R.Prime) (hRb : R∣b)
    (hsmall : ∀ q, q.Prime → q∣a → q<p)
    (hlarge : ∀ q, q.Prime → q∣b → R≤q)
    (hpa : a^3<p) (hRlarge : (a*p)^3<R)
    (hk : 4≤tau a) (hke : Even (tau a)) : DoubleGap (a*p*b) := by
  have ha1 : 1<a := by
    by_contra hn
    have H : a=1 := by omega
    subst a
    simp [tau] at hk
  have hap : a<p := by
    have ha3 : a ≤ a^3 := by
      calc
        a = a*1 := by simp
        _ ≤ a*a := Nat.mul_le_mul_left _ (by omega)
        _ ≤ a*a*a := by
          calc
            a*a = (a*a)*1 := by simp
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  have hap1 : 1<a*p := by
    have := hp.two_le
    nlinarith
  have hpR : a*p<R := by
    have hAP : a*p ≤ (a*p)^3 := by
      have hAP1 : 1≤a*p := by omega
      calc
        a*p = (a*p)*1 := by simp
        _ ≤ (a*p)*(a*p) := Nat.mul_le_mul_left _ hAP1
        _ ≤ ((a*p)*(a*p))*(a*p) := by
          simpa using Nat.mul_le_mul_left ((a*p)*(a*p)) hAP1
        _ = _ := by ring
    omega
  have hppb : ∀ q : ℕ, q.Prime → q∣p*b → p≤q := by
    intro q hq hqd
    rcases (hq.dvd_mul.mp hqd) with hqp|hqb
    · have h := (Nat.dvd_prime hp).mp hqp
      rcases h with h|h
      · exact False.elim (hq.ne_one h)
      · omega
    · have := hlarge q hq hqb
      nlinarith [hp.pos,ha]
  have hcop1 : Nat.Coprime a p := by
    by_contra h
    obtain ⟨q,hq,hqa,hqp⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hlt := hsmall q hq hqa
    rcases (Nat.dvd_prime hp).mp hqp with h|h
    · exact hq.ne_one h
    · omega
  have hcop2 : Nat.Coprime (a*p) b := by
    by_contra h
    obtain ⟨q,hq,hqap,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hqr := hlarge q hq hqb
    have hqle := Nat.le_of_dvd (by positivity : 0<a*p) hqap
    omega
  have hc1 : countLe (a*p*b) a = tau a := by
    rw [mul_assoc]
    exact countLe_mul_of_large_factors ha (Nat.mul_pos hp.pos hb) hap hppb
  have hc2 : countLe (a*p*b) (a*p) = tau (a*p) :=
    countLe_mul_of_large_factors (by positivity) hb hpR hlarge
  have htp : tau p=2 := by
    simp [tau,hp.divisors, Ne.symm hp.ne_one]
  have htm : tau (a*p)=2*tau a := by
    unfold tau
    rw [hcop1.card_divisors_mul]
    change tau a * tau p = 2*tau a
    rw [htp]
    ring
  have htn : Even (tau (a*p*b)) := by
    have he : tau (a*p*b)=tau (a*p)*tau b := hcop2.card_divisors_mul
    rw [he,htm]
    exact ⟨tau a*tau b,by ring⟩
  refine ⟨a,p,R,?_,divisorGap_mul_of_large_factors hap1 hb hpR hRb hlarge,hpa,hRlarge,?_,?_,?_,htn⟩
  · rw [mul_assoc]
    exact divisorGap_mul_of_large_factors ha1 (Nat.mul_pos hp.pos hb) hap (Nat.dvd_mul_right p b) hppb
  · rwa [hc1]
  · rwa [hc1]
  · rw [hc2,htm,hc1]

end
end ErdosHall
