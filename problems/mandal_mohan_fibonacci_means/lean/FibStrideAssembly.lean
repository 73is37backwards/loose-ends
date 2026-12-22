module

public import Mathlib
public import problems.mandal_mohan_fibonacci_means.lean.FibStrideCore
public import problems.mandal_mohan_fibonacci_means.lean.LeanClassics.FibCubes

@[expose] public section
open Nat Finset
namespace FibStride

theorem fib_even_index_period {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (Nat.fib (2*m) : ZMod (Nat.fib m)) = 0 ∧
    (Nat.fib (2*m+1) : ZMod (Nat.fib m)) = 1 := by
  constructor
  · rw [ZMod.natCast_eq_zero_iff]
    exact Nat.fib_dvd m (2*m) (dvd_mul_left _ _)
  · obtain ⟨j,hj⟩ : ∃ j, m=j+1 := ⟨m-1, by omega⟩
    subst m
    have hc := FibCubes.cassini j
    rw [hm.neg_one_pow] at hc
    have hcz := congrArg (Int.cast : ℤ → ZMod (Nat.fib (j+1))) hc
    push_cast at hcz
    have hz : (Nat.fib (j+1) : ZMod (Nat.fib (j+1))) = 0 := by simp
    rw [hz] at hcz
    have hs : (Nat.fib (j+1+1) : ZMod (Nat.fib (j+1))) =
        Nat.fib j := by
      rw [show j+1+1=j+2 by omega, Nat.fib_add_two]
      push_cast
      rw [hz, add_zero]
    rw [Nat.fib_two_mul_add_one]
    push_cast
    rw [hs,hz]
    rw [show j+2=j+1+1 by omega, hs] at hcz
    linear_combination hcz

theorem fib_prime_pair_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) : Nat.Coprime (Nat.fib (2*p)) (Nat.fib (2*q)) := by
  unfold Nat.Coprime
  rw [← Nat.fib_gcd, Nat.gcd_mul_left, (Nat.coprime_primes hp hq).2 hne]
  decide

theorem exception_finite (C : ℕ) (hC : C≠0) :
    {p : ℕ | p.Prime ∧ ¬ Nat.Coprime (Nat.fib (2*p)) C}.Finite := by
  let S : Set ℕ := {p | p.Prime ∧ ¬ Nat.Coprime (Nat.fib (2*p)) C}
  let f : ℕ → ℕ := fun p => Nat.gcd (Nat.fib (2*p)) C
  have maps : Set.MapsTo f S (Set.Iic C) := by
    intro p hp
    exact Nat.gcd_le_right _ (Nat.pos_of_ne_zero hC)
  have inj : Set.InjOn f S := by
    intro p hp q hq he
    by_contra hn
    have h1 : f p ∣ Nat.fib (2*p) := Nat.gcd_dvd_left _ _
    have h2 : f p ∣ Nat.fib (2*q) := he ▸ Nat.gcd_dvd_left _ _
    have hc := fib_prime_pair_coprime hp.1 hq.1 hn
    have hd : f p ∣ 1 := by
      rw [← hc]
      exact Nat.dvd_gcd h1 h2
    exact hp.2 (Nat.dvd_one.mp hd)
  exact Set.Finite.of_injOn maps inj (Set.finite_Iic C)

theorem finite_exception_prime (C B : ℕ) (hC : C≠0) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ p%30=17 ∧ Nat.Coprime (Nat.fib (2*p)) C := by
  let S : Set ℕ := {p | p.Prime ∧ ¬ Nat.Coprime (Nat.fib (2*p)) C}
  have hS : S.Finite := exception_finite C hC
  obtain ⟨b,hb⟩ := hS.bddAbove
  have hu : IsUnit (17 : ZMod 30) := by decide
  obtain ⟨p,hpB,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (max b B)
  have h30 : p % 30 = 17 := by
    have := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast] at this
  have hnot : p ∉ S := fun hs => by have := hb hs; omega
  have hco : Nat.Coprime (Nat.fib (2*p)) C := by
    by_contra hc
    exact hnot ⟨hp,hc⟩
  exact ⟨p, by omega,hp,h30,hco⟩


theorem rec_sum_divisible {n T : ℕ} (hT : T ∣ n+1) (cs : List (ℤ×ℤ))
    (u : ℕ → ℤ) (hu0 : u 0=0)
    (hper : Function.Periodic (fun i => (u i : ZMod n)) T)
    (hz : ∀ i, applyRec cs u i=0)
    (hcop : Nat.Coprime (evalRec (1:ℤ) cs).natAbs n) :
    (n:ℤ) ∣ ∑ i ∈ Icc 1 n, u i := by
  let v : ℕ → ZMod n := fun i => u i
  have hmap : ∀ i, applyRec cs v i = 0 := by
    intro i
    have := rec_map (Int.castRingHom (ZMod n)) cs u i
    rw [hz i] at this
    simpa [v] using this.symm
  have heval : ((evalRec (1:ℤ) cs : ℤ) : ZMod n) = evalRec (1:ZMod n) cs := by
    have he := eval_map (Int.castRingHom (ZMod n)) cs (1:ℤ)
    simpa only [Int.coe_castRingHom, map_one] using he
  have heunit : IsUnit (evalRec (1:ZMod n) cs) := by
    have hu : IsUnit ((evalRec (1:ℤ) cs).natAbs : ZMod n) := by
      simpa using (ZMod.unitOfCoprime (evalRec (1:ℤ) cs).natAbs hcop).isUnit
    rw [← heval]
    obtain ⟨a,ha | ha⟩ := Int.eq_nat_or_neg (evalRec (1:ℤ) cs)
    · rw [ha] at hu ⊢
      simpa using hu
    · rw [ha] at hu ⊢
      simpa using hu.neg
  have hzero : (∑ i ∈ range T, v i) = 0 := by
    have hs := rec_sum_period cs hper
    rw [Finset.sum_eq_zero (fun i _ => hmap i)] at hs
    exact (heunit.mul_right_eq_zero).1 hs.symm
  have hblocks : ∀ k, ∑ i ∈ range (k*T), v i=0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k+1)*T=k*T+T by ring, sum_range_add, ih, zero_add]
      have hshift : ∀ x, v (k*T+x)=v x := by
        intro x
        rw [add_comm]
        exact (hper.nsmul k) x
      rw [sum_congr rfl fun x _ => hshift x, hzero]
  obtain ⟨k,hk⟩ := hT
  have hfull : ∑ i ∈ range (n+1), v i=0 := by
    rw [hk,mul_comm]
    exact hblocks k
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hIcc : ∑ i ∈ Icc 1 n, v i = ∑ i ∈ range (n+1), v i := by
    rw [Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [v,hu0,add_comm]
  exact hIcc.trans hfull

end FibStride
