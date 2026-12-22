module

public import problems.mary_partition_residues.lean.BinaryProjection
public import problems.mary_partition_residues.lean.TruncatedSetup

@[expose] public section
noncomputable section
namespace EvenAry.Truncated
open Polynomial
open scoped Polynomial
theorem MixedSetup.binary_H {a : ℕ} (D : MixedSetup 2 1 a) :
    D.H = binaryH D.n := by
  have he : Even D.N := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣8) D.hN8)
  have he' : ((-1:ZMod (2^a))^D.N)=1 := he.neg_one_pow
  have hfix : (zeroT 2 D.n)^[D.N] (binaryH (R:=ZMod (2^a)) D.n)=binaryH D.n := by
    rw [binaryH_iterate D.n (by have := D.hn; omega) D.nil2,he',one_smul]
  have h := D.line _ hfix
  rw [binaryH0 D.n (by have := D.hn; omega),one_smul] at h
  exact h.symm

theorem MixedSetup.binary_lam {a : ℕ} (D : MixedSetup 2 1 a) : D.lam = -1 := by
  have hH := D.binary_H
  have h := D.eigen
  rw [hH,binaryH_eigen D.n (by have := D.hn; omega) D.nil2] at h
  have he := congrFun h (⟨0,by have := D.hn; omega⟩ : Fin D.n)
  simp only [Pi.smul_apply,smul_eq_mul,binaryH0,mul_one] at he
  exact he.symm


end EvenAry.Truncated
