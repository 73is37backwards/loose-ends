module

public import problems.mary_partition_residues.lean.TruncatedPairReduction
public import problems.mary_partition_residues.lean.MaryResetSpecialize

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset

theorem zeroT_iterate_intmap {R : Type*} [CommRing R] (m n N : ℕ)
    (h : (m:R)^n=0) (p : ℤ[X]) :
    (zeroT m n)^[N] (low n (p.map (Int.castRingHom R))) =
      low n ((MaryReset.iter m (digitD m) (digitA m) N p).map (Int.castRingHom R)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',ih,zeroT_low m n h,
      MaryReset.iter,← MaryReset.polyZero_eq_T,map_zeroR]

theorem zeroT_odd_reset (m e n E : ℕ) [NeZero e] (hm : 2≤m) (he : Odd e)
    (hn : 0<n) (hE : 1≤E) (hpow : e∣m^E) (hnpow : e∣m^n)
    (v : Fin n→ZMod e) :
    (zeroT m n)^[n*E] v=0 := by
  let p := lift (fun i=>((v i).val:ℤ))
  have hp : low n (p.map (Int.castRingHom (ZMod e)))=v := by
    unfold p
    rw [lift_map,low_lift]
    ext i
    simp
  have hnil : (m:ZMod e)^n=0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact hnpow
  rw [← hp,zeroT_iterate_intmap m n (n*E) hnil p]
  let g := e.gcd m
  have hg1 : g∣m := Nat.gcd_dvd_right e m
  have hg2 : Odd g := he.of_dvd_nat (Nat.gcd_dvd_left e m)
  have hg3 : g∣tri m := Mary.odd_dvd_tri hg2 hg1
  have hpd : e∣g^E := MaryReset.gcd_pow_dvd m e E (by omega) (NeZero.ne e) hE hpow
  have hd : e∣m^(n-1+2) := by
    rw [show n-1+2=n+1 by omega,pow_succ]
    exact dvd_mul_of_dvd_left hnpow _
  have near := MaryReset.iter_reset (m:ℤ) (e:ℤ) (g:ℤ) (digitD m) (digitA m) p (n-1) E
    (digitD_coeff_zero m) (by exact_mod_cast hd) (by exact_mod_cast hg1)
    (by rw [digitA_coeff_zero]; exact_mod_cast hg3) (by exact_mod_cast hpd)
  rw [show n-1+1=n by omega] at near
  ext i
  simp only [low,coeff_map,Pi.zero_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (MaryReset.near_coeff near i.isLt)

theorem zeroT_odd_reset_after (m e n E N : ℕ) [NeZero e] (hm : 2≤m) (he : Odd e)
    (hn : 0<n) (hE : 1≤E) (hpow : e∣m^E) (hnpow : e∣m^n)
    (hN : n*E≤N) (v : Fin n→ZMod e) :
    (zeroT m n)^[N] v=0 := by
  rw [show N=N-n*E+n*E by omega,Function.iterate_add_apply,
    zeroT_odd_reset m e n E hm he hn hE hpow hnpow]
  have hz : zeroT m n (0:Fin n→ZMod e)=0 := by
    unfold zeroT
    rw [lift_zero,zeroR_zero]
    ext i
    simp [low]
  induction N-n*E with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,hz]

end EvenAry.Truncated
