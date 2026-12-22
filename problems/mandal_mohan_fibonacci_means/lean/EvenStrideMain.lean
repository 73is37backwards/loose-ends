module

public import problems.mandal_mohan_fibonacci_means.lean.EvenStride
public import problems.mandal_mohan_fibonacci_means.lean.Lift

@[expose] public section
open EvenStrideLift
namespace EvenStride
theorem linearFib : LinearFib F := by
  refine ⟨rfl,rfl,?_⟩
  intro u t
  rw [(shift u t).1]
  grind

theorem oddPeriod (m : Nat) (hm : m%2=1) (hm5 : 5≤m) :
    ∃ q : Nat, q%2=1 ∧ 1<q ∧ Period F q (2*m) := by
  obtain ⟨q,hq,hq',⟨c,hc⟩⟩ := existsOddDivisor m hm hm5
  refine ⟨q,hq,hq',?_⟩
  intro u
  rw [doubleShift u m hm,hc]
  exact ⟨c*F (u+m),by grind⟩

theorem period8 : Period F 3 8 := by
  intro u
  rw [(shift u 8).1]
  have h8 : F 8 = 21 := by decide
  have h9 : F 9 = 34 := by decide
  rw [h8,h9]
  exact ⟨7*F (u+1)+4*F u,by grind⟩

theorem admissibleStride (d : Nat) (he : d%2=0) (hd : 8≤d) (hd12 : d≠12) :
    ∃ q : Nat, q%2=1 ∧ 1<q ∧ Period F q d := by
  by_cases h8 : d%8=0
  · refine ⟨3,by decide,by decide,?_⟩
    have hh := period_mul period8 (d/8)
    have h : d/8*8 = d := by omega
    rwa [h] at hh
  by_cases h4 : d%4=0
  · have hm : (d/4)%2=1 := by omega
    have hm5 : 5≤d/4 := by omega
    obtain ⟨q,hq,hq',hp⟩ := oddPeriod (d/4) hm hm5
    refine ⟨q,hq,hq',?_⟩
    have hh := period_mul hp 2
    have h : 2*(2*(d/4)) = d := by omega
    rwa [h] at hh
  · have hm : (d/2)%2=1 := by omega
    have hm5 : 5≤d/2 := by omega
    obtain ⟨q,hq,hq',hp⟩ := oddPeriod (d/2) hm hm5
    refine ⟨q,hq,hq',?_⟩
    have hh : 2*(d/2)=d := by omega
    rwa [hh] at hp

theorem arbitraryOffsetAllPowers (d : Nat) (he : d%2=0) (hd : 8≤d) (hd12 : d≠12) :
    ∃ q : Nat, q%2=1 ∧ 1<q ∧ ∀ r k a : Nat,
      (q:Int)^a ∣ sumN (fun i => F (r+d*(i+1))^k) (q^a) := by
  obtain ⟨q,hq,hq',hp⟩ := admissibleStride d he hd hd12
  exact ⟨q,hq,hq',fun r k a => all_means linearFib hp r k a⟩

theorem pow_large (q a : Nat) (hq : 1<q) : a<q^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.pow_succ]
    have h1 : q^a * 2 ≤ q^a * q := Nat.mul_le_mul_left _ (by omega)
    omega

theorem pow_odd (q a : Nat) (hq : q%2=1) : q^a%2=1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,hq]

theorem arbitrarilyLargeOddMeans (d r k : Nat) (he : d%2=0) (hd : 8≤d) (hd12 : d≠12) :
    ∀ B : Nat, ∃ n : Nat, B<n ∧ n%2=1 ∧ (n:Int) ∣ sumN (fun i => F (r+d*(i+1))^k) n := by
  intro B
  obtain ⟨q,hq,hq',hh⟩ := arbitraryOffsetAllPowers d he hd hd12
  refine ⟨q^B,pow_large q B hq',pow_odd q B hq,?_⟩
  rw [Int.natCast_pow]
  exact hh r k B

end EvenStride
