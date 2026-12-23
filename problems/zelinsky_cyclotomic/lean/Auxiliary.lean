module

public import problems.zelinsky_cyclotomic.lean.Necessity
public import problems.zelinsky_cyclotomic.lean.FixedTau
public import problems.zelinsky_cyclotomic.lean.Sufficiency

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Polynomial
namespace TauConstruction

/-- Finite prime-set condition, independent of the cyclotomic hypothesis. -/
def HasCompatiblePrimeSet (Q : ℤ[X]) : Prop :=
  ∃ S : Finset ℕ, S.Nonempty ∧ (∀ q ∈ S, q.Prime) ∧
    ∀ q ∈ S, ∃ u : (ZMod q)ˣ, Q.eval₂ (Int.castRingHom (ZMod q))
      ((u : ZMod q) ^ (S.gcd (fun j => j-1))) = 0

/-- The nonzero constant term modulo every prime ensures all the local roots are units. -/
theorem compatible_of_solution {Q : ℤ[X]} (h0 : Q.eval 0 = 1 ∨ Q.eval 0 = -1)
    {n : ℕ} (hn : 1 < n) (hd : (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)) :
    HasCompatiblePrimeSet Q := by
  classical
  let S := n.divisors.card.primeFactors
  let D := S.gcd (fun j => j-1)
  have hc : 1 < n.divisors.card := by
    apply Finset.one_lt_card_iff.mpr
    exact ⟨1, n, Nat.one_mem_divisors.mpr (by omega), Nat.mem_divisors_self _ (by omega), by omega⟩
  have hc0 : n.divisors.card ≠ 0 := by omega
  have hS : S.Nonempty := Nat.nonempty_primeFactors.mpr hc
  obtain ⟨u,hu⟩ := TauCyclotomic.exists_power_of_tau_prime_congruence n D (by omega)
    (fun q hq hqd => Finset.gcd_dvd (Nat.mem_primeFactors.mpr ⟨hq,hqd,hc0⟩))
  refine ⟨S,hS,fun q hq => Nat.prime_of_mem_primeFactors hq,?_⟩
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hp⟩
  have hqd : (q : ℤ) ∣ Q.eval (n : ℤ) :=
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)).trans hd
  have hr : Q.eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (Q.eval (n : ℤ)) q).mpr hqd
  have hnr : (n : ZMod q) ≠ 0 := by
    intro hz
    rw [hz] at hr
    have hh : ((Q.eval 0 : ℤ) : ZMod q) = 0 := by simpa [← Polynomial.coeff_zero_eq_eval_zero] using hr
    rcases h0 with h|h <;> simp [h] at hh
  have hdpos : 0 < D := by
    by_contra! h
    have hdz : D = 0 := by omega
    obtain ⟨w,hw⟩ := hS
    have hwd : D ∣ w-1 := Finset.gcd_dvd hw
    have hpw := (Nat.prime_of_mem_primeFactors hw).one_lt
    rw [hdz,zero_dvd_iff] at hwd
    omega
  have hur : (u : ZMod q) ≠ 0 := by
    intro hz
    apply hnr
    simp [hu, Nat.cast_pow, hz, zero_pow hdpos.ne']
  refine ⟨Units.mk0 (u : ZMod q) hur,?_⟩
  simpa [hu, Nat.cast_pow] using hr

theorem prime_set_criterion (Q : ℤ[X]) (h0 : Q.eval 0 = 1 ∨ Q.eval 0 = -1) :
    (∃ n : ℕ, 1 < n ∧ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)) ↔ HasCompatiblePrimeSet Q := by
  constructor
  · rintro ⟨n,hn,hd⟩
    exact compatible_of_solution h0 hn hd
  · rintro ⟨S,hS,hp,H⟩
    classical
    let u (q : ℕ) : (ZMod q)ˣ := if hq : q ∈ S then (H q hq).choose else 1
    have hi := infinite_fixed_tau Q S hS hp u (fun q hq => by
      simpa [u,hq] using (H q hq).choose_spec)
    obtain ⟨n,hn,hn1⟩ := Set.infinite_iff_exists_gt.mp hi 1
    exact ⟨n,hn1,hn.2.2⟩

/-- Every compatible prime set yields infinitely many positive solutions. -/
theorem infinite_of_compatible_prime_set {Q : ℤ[X]} (h : HasCompatiblePrimeSet Q) :
    {n : ℕ | 0 < n ∧ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)}.Infinite := by
  obtain ⟨S,hS,hp,H⟩ := h
  classical
  let u (q : ℕ) : (ZMod q)ˣ := if hq : q ∈ S then (H q hq).choose else 1
  have hi := infinite_fixed_tau Q S hS hp u (fun q hq => by
    simpa [u,hq] using (H q hq).choose_spec)
  apply Set.Infinite.mono _ hi
  intro n hn
  exact ⟨hn.1,hn.2.2⟩

/-- For unit constant term, the existence of one nontrivial positive solution
is already equivalent to infinitely many positive solutions. -/
theorem prime_set_infinite_criterion (Q : ℤ[X]) (h0 : Q.eval 0 = 1 ∨ Q.eval 0 = -1) :
    {n : ℕ | 0 < n ∧ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)}.Infinite ↔
      HasCompatiblePrimeSet Q := by
  constructor
  · intro hi
    obtain ⟨n,hn,hn1⟩ := Set.infinite_iff_exists_gt.mp hi 1
    exact compatible_of_solution h0 hn1 hn.2
  · exact infinite_of_compatible_prime_set

/-- Finite product at the empty index set is one. -/
theorem empty_product_only_one {ι : Type*} (m : ι → ℕ) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ (productQ ∅ m).eval (n : ℤ)} = {1} := by
  ext n
  constructor
  · intro hn
    obtain ⟨hpos,hd⟩ := hn
    have hd' : n.divisors.card ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa [productQ] using hd)
    have hc : n.divisors.card = 1 := Nat.dvd_one.mp hd'
    exact (Nat.divisors_card_eq_one_iff n).mp hc
  · rintro rfl
    simp

end TauConstruction
