module


public import problems.mary_partition_residues.lean.MaryResetIndex
public import problems.mary_partition_residues.lean.Abstract

@[expose] public section

open Polynomial
namespace MaryReset
noncomputable section

def actualModel {m D E : ℕ} (hm : 3≤m) (hD : D∣m^E) (hDodd : Odd D) (hE : 1≤E) :
    SmoothOdd.Model m D where
  B := Mary.block m (by omega)
  Valid := fun d t => Near (E+1) d (EvenAry.PolyPrefix (Mary.block m (by omega)) t)
  F := Mary.effective m (by omega) (resetLength E)
  E := nextIndex m E
  R := resetIndex m E
  h0 := Mary.block_zero m (by omega)
  hvalid0 := fun _ _ => actual_valid_initial (by omega)
  heff := by
    intro d hdD t j hj hj' h
    constructor
    · exact state_reset (by omega) hD hDodd hE hdD (m*t+(j-1))
    · simpa [Nat.mul_comm,nextIndex] using state_extend (by omega) hD hdD h j ⟨hj,hj'⟩
  hemono := fun _ _ _ _ => next_mono hm
  hegrow := fun _ => next_grows hm
  hreset := fun _ hdD t => state_reset (by omega) hD hDodd hE hdD t
  hrkeep := fun _ hdD _ h => state_zeros (by omega) hD hdD h (resetLength E)
  hrgrow := fun _ ht => reset_grows hm hE ht
  hFmod := fun j hj hj' => Mary.effective_mod_base m (by omega) (resetLength E) j ⟨hj,hj'⟩
  hFp := by
    intro p hp hpd
    have hpm := hp.dvd_of_dvd_pow (hpd.trans hD)
    have hL : 1≤resetLength E := by unfold resetLength; exact Nat.mul_pos (by omega) (by omega)
    exact Mary.effective_prime_eq m (by omega) p (hDodd.of_dvd_nat hpd) hpm (resetLength E) hL
  hFminus := by
    intro p hp hpd
    exact effective_minus_one hm (hDodd.of_dvd_nat hpd) (hp.dvd_of_dvd_pow (hpd.trans hD)) hE

theorem actual_odd_smooth {m D : ℕ} (hm : 3≤m) (hDodd : Odd D)
    (H : SmoothOdd.Supported m D) {r : ℕ} (hr : r<m*D) (N : ℕ) :
    ∃ n>N, Mary.b m (by omega) n%(m*D)=r := by
  have hdpos : 0<D := by obtain ⟨x,hx⟩ := hDodd; omega
  have hD : D∣m^D := by
    apply (Nat.dvd_pow_self_iff (by omega) (by omega)).2
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp,H p hpp hpd,by omega⟩
  let M := actualModel hm hD hDodd (by omega)
  obtain ⟨t,ht,htB,hvalid⟩ := SmoothOdd.abstract_unbounded hm M hDodd H r (N+1)
  have htB' : Mary.block m (by omega) t ≡ r [MOD m*D] := htB
  have ht' : 0<t := by omega
  have hv : Near (D+1) D (EvenAry.PolyPrefix (Mary.block m (by omega)) t) := hvalid
  obtain ⟨n,hn,hmod⟩ := state_unboundedness (m:=m) (by omega) hD ht' hv htB' N
  refine ⟨n,hn,?_⟩
  unfold Nat.ModEq at hmod
  rwa [Nat.mod_eq_of_lt hr] at hmod

end
end MaryReset
