module

public import problems.mary_partition_residues.lean.FullClassification
public import problems.mary_partition_residues.lean.Odd2CompleteTwo
public import problems.mary_partition_residues.lean.TruncatedSixActual

@[expose] public section

namespace MaryClassification
open EvenAry.Truncated EvenAry SmoothOdd

/-- Actual setup and lift for the base 2 modulo 8 case. -/
theorem actual_two {m e a : ℕ} (hm : 3≤m) (hm8 : m%8=2) (he : Odd e)
    (H : Supported m e) (ha : 3≤a) {r : ℕ} (hr : r<m*(2^a*e)) (N : ℕ) :
    ∃ n>N, Count m hm n%(m*(2^a*e))=r := by
  have hm4 : m%4=2 := by omega
  have hhme : Even m := Nat.even_iff.mpr (by omega)
  have hepos := he.pos
  let : NeZero m := ⟨by omega⟩
  let : NeZero e := ⟨hepos.ne'⟩
  let : NeZero (m*(2^a*e)) := ⟨by positivity⟩
  have hpow : e∣m^e := SmoothOdd.dvd_pow_of_supported (by omega) hepos H
  obtain ⟨D⟩:=exists_mixed_setup m e a e (by omega) hhme (tri_odd_of_mod4_two m hm4) he ha hepos hpow
  obtain ⟨s,hs,hsr⟩:=D.coverage_two (by omega) hm8 ha he H r
  obtain ⟨n,hn,heq⟩:=D.reach_unbounded_b (by omega) s hs N
  rw [hsr] at heq
  have hmEq := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
  exact ⟨n,hn,(show Count m hm n%(m*(2^a*e))=r%(m*(2^a*e)) from hmEq).trans (Nat.mod_eq_of_lt hr)⟩

theorem six_unit {r e : ℕ} (H : Supported 6 e) (hr2 : ¬2∣r) (hr3 : ¬3∣r) :
    r.Coprime (6*e) := by
  by_contra hn
  obtain ⟨p,hp,hpr,hpe⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
  have hp6 : p∣6 := by
    rcases hp.dvd_mul.mp hpe with h|h
    · exact h
    · exact H p hp h
  have hp23 : p=2 ∨ p=3 := by
    have h := hp.dvd_mul.mp (show p∣2*3 from hp6)
    rcases h with h|h
    · left; exact (Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one
    · right; exact (Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left hp.ne_one
  rcases hp23 with rfl|rfl <;> contradiction

theorem six_allowed_unit_mod4 {r : ℕ} (hr : Allowed r) (hr2 : ¬2∣r) (hr3 : ¬3∣r) : r%4=1 := by
  unfold Allowed at hr
  rw [Nat.dvd_iff_mod_eq_zero] at hr2 hr3
  omega

theorem mixed_coverage : MixedCoverage := by
  intro m e a hm hm4 he H ha r hr hallowed N
  have hm8 : m%8=2 ∨ m%8=6 := by omega
  rcases hm8 with h2|h6
  · exact actual_two hm h2 he H ha hr N
  · by_cases h : m=6
    · subst m
      have hr' : Allowed r := hallowed.resolve_left (by simp)
      obtain ⟨t,ht,heq⟩:= (actual_six_exact (a:=a) he H r).mpr (Or.inr hr') N
      exact ⟨t,ht,heq.trans (Nat.mod_eq_of_lt hr)⟩
    · have hlt : 6<m := by omega
      obtain ⟨t,ht,heq⟩:=actual_mod8_six (a:=a) h6 hlt he H r N
      exact ⟨t,ht,heq.trans (Nat.mod_eq_of_lt hr)⟩

/-- Final complete coverage of the literal m-ary partition count at any
positive modulus supported on the prime divisors of the base. -/
theorem actual_full_coverage {m M : ℕ} (hm : 3≤m) (hM : 0<M)
    (H : Supported m M) {r : ℕ} (hr : r<M) :
    Permit m M r ↔ ∀ N, ∃ n>N, Count m hm n%M=r := by
  constructor
  · exact fun h N=>full_coverage mixed_coverage hm hM H hr h N
  · intro h
    obtain ⟨n,hn,he⟩:=h 0
    exact (supported_occurs_iff mixed_coverage hm hM H hr).mp ⟨n,he⟩

theorem actual_full_occurs {m M : ℕ} (hm : 3≤m) (hM : 0<M)
    (H : Supported m M) {r : ℕ} (hr : r<M) :
    (∃ n, Count m hm n%M=r) ↔ Permit m M r :=
  supported_occurs_iff mixed_coverage hm hM H hr

end MaryClassification
