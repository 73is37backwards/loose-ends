module

public import problems.mary_partition_residues.lean.TruncatedOddReset

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

/-- All constructive finite-state projection data for an even base with odd triangular
number and an odd-supported extra modulus. -/
structure MixedSetup (m e a : ℕ) where
  n : ℕ
  N : ℕ
  hn : 1<n
  hN : 2≤N
  hN8 : 8∣N
  cop : (2^a).Coprime e
  nil2 : (m:ZMod (2^a))^n=0
  nilOdd : (m:ZMod e)^n=0
  nilMixed : (m:ZMod (2^a*e))^n=0
  H : Fin n→ZMod (2^a)
  H0 : H ⟨0,by omega⟩=1
  H1 : ∀ ha : 1≤a, red2 a ha (H ⟨1,hn⟩)=1
  lam : ZMod (2^a)
  lamUnit : IsUnit lam
  lamFormula : lam=(m:ZMod (2^a))*(m:ZMod (2^a))*H ⟨1,hn⟩+(tri m:ZMod (2^a))
  eigen : zeroT m n H=lam • H
  line : ∀ v : Fin n→ZMod (2^a), (zeroT m n)^[N] v=v → v=v ⟨0,by omega⟩ • H
  oddReset : ∀ v : Fin n→ZMod e, (zeroT m n)^[N] v=0
  projection : ∀ s : State m (2^a*e) n,
    (step m (2^a*e) n 0 (by omega))^[N] ((step m (2^a*e) n 0 (by omega))^[N] s)=
      (step m (2^a*e) n 0 (by omega))^[N] s

theorem exists_mixed_setup (m e a E : ℕ) (hm : 2≤m) (hme : Even m) (hc : Odd (tri m))
    (he : Odd e) (ha : 3≤a) (hE : 1≤E) (hpow : e∣m^E) :
    Nonempty (MixedSetup m e a) := by
  let : NeZero m := ⟨by omega⟩
  let : NeZero e := ⟨by obtain ⟨k,hk⟩ := he; omega⟩
  let : NeZero (2^a*e) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne e)⟩
  let n := a+E+2
  have hn : 1<n := by dsimp [n]; omega
  have h2m : 2∣m := even_iff_two_dvd.mp hme
  have h2pow : 2^a∣m^a := pow_dvd_pow_of_dvd h2m _
  have hprod : 2^a*e∣m^n := by
    unfold n
    rw [pow_add,pow_add]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h2pow hpow) _
  have hqpow : 2^a∣m^n := dvd_trans (dvd_mul_right _ _) hprod
  have hepow : e∣m^n := dvd_trans (dvd_mul_left _ _) hprod
  have nil2 : (m:ZMod (2^a))^n=0 := by rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]; exact hqpow
  have nilOdd : (m:ZMod e)^n=0 := by rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]; exact hepow
  have nilMixed : (m:ZMod (2^a*e))^n=0 := by rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]; exact hprod
  have hcq : (2^a).Coprime e := (Nat.coprime_two_left.mpr he).pow_left _
  obtain ⟨N,hN,hN8,hProj,hLinProj⟩ := exists_projection m (2^a*e) n a 8 (n*E+n+2)
    (by omega) (by omega) nil2
  have hNn : n≤2^N := by
    have := Nat.lt_two_pow_self (n:=N)
    omega
  obtain ⟨H,hH0,hHfix,hLine⟩ := zeroLin_fixed_line m n a N hme hc (by omega) (by omega) hNn nil2 hLinProj
  obtain ⟨lam,hEig,hLam⟩ := stable_eigen m n a N hn nil2 H hH0 hHfix hLine
  have hLamOdd : red2 a (by omega) lam=1 := by
    rw [hLam,map_add,map_mul,map_mul,map_natCast,hme.natCast_zmod_two,zero_mul,zero_mul,zero_add,map_natCast,hc.natCast_zmod_two]
  have hLamUnit := red2_one_unit a (by omega) lam hLamOdd
  have hH1 := fixed_H_linear_parity m n a hme hc hn (by omega) H hH0 lam hEig hLamOdd
  refine ⟨⟨n,N,hn,by omega,hN8,hcq,nil2,nilOdd,nilMixed,H,hH0,fun _=>hH1,lam,
    hLamUnit,hLam,hEig,?_,?_,hProj⟩⟩
  · intro v hv
    exact hLine v (by rw [zeroLin_pow_apply]; exact hv)
  · exact zeroT_odd_reset_after m e n E N hm he (by omega) hE hpow hepow (by omega)

end EvenAry.Truncated
