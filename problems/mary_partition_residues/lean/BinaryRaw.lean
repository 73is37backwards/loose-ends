module

public import problems.mary_partition_residues.lean.BinaryStable
public import problems.mary_partition_residues.lean.TruncatedState

@[expose] public section
noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset
open scoped Polynomial
variable {R : Type*} [CommRing R]

theorem binaryGeom_low_mul (n : ℕ) :
    low n ((1+X)*(binaryGeom (R:=R) n))=low n 1 := by
  rw [low_eq_iff,binaryGeom_mul,
    show (1:R[X])-(-X)^n-1=-(-X)^n by ring,
    show -(X:R[X])=(-1:R[X])*X by ring,mul_pow]
  exact dvd_neg.mpr (dvd_mul_left _ _)

theorem binary_digit_poly (n : ℕ) (hn : 0<n) (h : (2:R)^n=0) (x y : R) :
    digitT 2 n 1 x (y • binaryH (R:=R) n) hn = low n (C (x+y)) := by
  let G : R[X] := binaryGeom n
  have hP : low n ((1+X)*zeroR 2 G)=low n (-(1:R[X])) := by
    have hh := low_mul_left n (zeroR 2 G) (-G) (1+X) (binaryGeom_eigen n hn h)
    rw [mul_neg] at hh
    have hneg : low n (-((1+X)*G))=low n (-(1:R[X])) := by
      change low n (-((1+X)*binaryGeom n))=_
      exact congrArg Neg.neg (binaryGeom_low_mul (R:=R) n)
    exact hh.trans hneg
  have hterm : low n ((1+X)*zeroR 2 (y•G))=low n (C (-y)) := by
    rw [zeroR_smul,mul_smul_comm,low_smul,hP,←low_smul]
    congr 1
    rw [← C_mul',mul_neg,mul_one,map_neg]
  have hcoeff : (y•G).coeff 0=y := by
    rw [←C_mul',mul_coeff_zero,coeff_C_zero,binaryGeom_const n hn]
    simp
  change digitT 2 n 1 x (y • low n G) hn = _
  rw [←low_smul,digitT_low 2 n 1 h hn, pow_one,hcoeff,digitAR_one,digitDR_one]
  rw [low_add,low_add,hterm]
  simp only [mul_one,← low_add,← map_add]
  congr 1
  ring


theorem binary_raw_rank_one (q n : ℕ) [NeZero q] (hn : 0<n)
    (h : (2:ZMod q)^n=0) (x : ZMod (2*q)) (y : ZMod q) :
    step 2 q n 1 hn (x,y • binaryH n) =
      (x.val+y.val) • ((2:ZMod (2*q)),low n (1:(ZMod q)[X])) := by
  let : NeZero (2*q : ℕ) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne q)⟩
  let cx := x.val
  let cy := y.val
  have hx : (cx:ZMod (2*q))=x := ZMod.natCast_zmod_val x
  have hy : (cy:ZMod q)=y := ZMod.natCast_zmod_val y
  apply Prod.ext
  · change (2:ZMod (2*q))*x+mulLift 2 q (y*binaryH n ⟨0,hn⟩) =
      (cx+cy) • (2:ZMod (2*q))
    rw [binaryH0,mul_one,←hx,←hy,mulLift_natCast,nsmul_eq_mul]
    push_cast
    ring
  · change digitT 2 n 1 (reduce 2 q x) (y • binaryH n) hn =
      (cx+cy) • low n (1:(ZMod q)[X])
    rw [binary_digit_poly n hn h,←hx,←hy,map_natCast]
    ext i
    change (C ((cx:ZMod q)+(cy:ZMod q))).coeff (i:ℕ) = (cx+cy) • (1:(ZMod q)[X]).coeff (i:ℕ)
    rw [Polynomial.coeff_C,Polynomial.coeff_one]
    split_ifs with hi <;> simp [nsmul_eq_mul,Nat.cast_add]


end EvenAry.Truncated
