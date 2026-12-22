module

public import problems.mary_partition_residues.lean.BinaryStable

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial
open scoped Polynomial

theorem binaryH_iterate {R : Type*} [CommRing R] (n : ℕ) (hn : 0<n)
    (h : (2:R)^n=0) (k : ℕ) :
    (zeroT 2 n)^[k] (binaryH (R:=R) n) = ((-1:R)^k) • binaryH n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,←zeroLin_apply R 2 n h,map_smul,zeroLin_apply,
      binaryH_eigen n hn h,smul_smul,pow_succ]

structure BinaryProjection (a : ℕ) where
  n : ℕ
  N : ℕ
  hn : 1<n
  hN : n<N
  hN8 : 8∣N
  nil : (2:ZMod (2^a))^n=0
  projection : ∀ s : State 2 (2^a) n,
    (step 2 (2^a) n 0 (by omega))^[N] ((step 2 (2^a) n 0 (by omega))^[N] s)
      = (step 2 (2^a) n 0 (by omega))^[N] s
  line : ∀ v : Fin n→ZMod (2^a), (zeroT 2 n)^[N] v=v →
    v=v ⟨0,by omega⟩ • binaryH n

theorem exists_binary_projection (a : ℕ) (ha : 1≤a) : Nonempty (BinaryProjection a) := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let n:=a+2
  have hn : 1<n := by dsimp [n]; omega
  have hnil : (2:ZMod (2^a))^n=0 := by
    change ((2:ℕ):ZMod (2^a))^n=0
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow _ (by dsimp [n]; omega)
  obtain ⟨N,hN,hN8,hProj,hLinProj⟩ := exists_projection 2 (2^a) n a 8 n
    (by omega) (by decide) hnil
  have hNn : n≤2^N := by
    have := Nat.lt_two_pow_self (n:=N)
    omega
  obtain ⟨H,hH0,hHfix,hLine⟩ := zeroLin_fixed_line 2 n a N (by decide) (by decide)
    (by omega) ha hNn hnil hLinProj
  have he : Even N := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣8) hN8)
  have he' : ((-1:ZMod (2^a))^N)=1 := he.neg_one_pow
  have hfix : (zeroT 2 n)^[N] (binaryH (R:=ZMod (2^a)) n)=binaryH n := by
    rw [binaryH_iterate n (by omega) hnil,he',one_smul]
  have h := hLine _ (by rwa [zeroLin_pow_apply])
  rw [binaryH0 n (by omega),one_smul] at h
  refine ⟨⟨n,N,hn,hN,hN8,hnil,hProj,?_⟩⟩
  intro v hv
  rw [h]
  exact hLine v (by rwa [zeroLin_pow_apply])

end EvenAry.Truncated
