module

public import problems.mandal_mohan_fibonacci_means.lean.EvenStrideMain
public import problems.mandal_mohan_fibonacci_means.lean.Anti
public import problems.mandal_mohan_fibonacci_means.lean.ExtraFib

@[expose] public section

open EvenStrideLift EvenStride
namespace EvenStrideFinal

theorem uniformOddBase (d k : Nat) (he : d%2=0) (hd : 4≤d) (hd6 : d≠6) :
    ∃ q : Nat, q%2=1 ∧ 1<q ∧ ∀ r a : Nat,
      (q:Int)^a ∣ sumN (fun i => F (r+d*(i+1))^k) (q^a) := by
  by_cases h4 : d%4=0
  · by_cases hk : k%2=0
    · by_cases h8 : d%8=0
      · refine ⟨3,by decide,by decide,?_⟩
        intro r a
        have hp := period_mul period8 (d/8)
        have h : d/8*8=d := by omega
        rw [h] at hp
        exact all_means linearFib hp r k a
      · have hd' : d%8=4 := by omega
        exact ⟨3,by decide,by decide,fun r a => EvenStrideAnti.evenPowers4 d r k hd' hk a⟩
    · have hk' : k%2=1 := by omega
      refine ⟨5,by decide,by decide,?_⟩
      intro r a
      cases a with
      | zero => simp
      | succ a => exact ExtraFib.odd_powers r d k h4 hk' a
  · have hd' : 8≤d := by omega
    have hd12 : d≠12 := by omega
    obtain ⟨q,hq,hq',hh⟩ := arbitraryOffsetAllPowers d he hd' hd12
    exact ⟨q,hq,hq',fun r a => hh r k a⟩

theorem allEvenStridesExceptTwoAndSix (d r k : Nat) (he : d%2=0) (hd : 4≤d) (hd6 : d≠6) :
    ∀ B : Nat, ∃ n : Nat, B<n ∧ n%2=1 ∧ (n:Int) ∣ sumN (fun i => F (r+d*(i+1))^k) n := by
  intro B
  obtain ⟨q,hq,hq',hh⟩ := uniformOddBase d k he hd hd6
  refine ⟨q^B,pow_large q B hq',pow_odd q B hq,?_⟩
  rw [Int.natCast_pow]
  exact hh r B

end EvenStrideFinal
