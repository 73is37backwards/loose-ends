module

public import problems.mary_partition_residues.lean.TruncatedEigen

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset
open scoped Polynomial

variable {R : Type*} [CommRing R]

def binaryGeom : ℕ → R[X]
  | 0 => 0
  | n+1 => 1-X*binaryGeom n

theorem binaryGeom_mul (n : ℕ) :
    (1+X)*(binaryGeom (R:=R) n)=1-(-X)^n := by
  induction n with
  | zero => simp [binaryGeom]
  | succ n ih =>
    rw [binaryGeom]
    calc
      _ = 1+X-X*((1+X)*binaryGeom n) := by ring
      _ = _ := by rw [ih,pow_succ]; ring

theorem binaryGeom_const (n : ℕ) (hn : 0<n) :
    (binaryGeom (R:=R) n).coeff 0=1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [binaryGeom]

theorem digitYR_two : (digitYR 2 : R[X])=(1+X)^2-1 := by
  simp [digitYR,digitY,Polynomial.map_pow]

theorem digitAR_two : (digitAR 2 : R[X])=3+X := by
  simp [digitAR,digitA]
  ring

theorem digitAR_one : (digitAR 1 : R[X])=1 := by simp [digitAR,digitA]
theorem digitDR_one : (digitDR 1 : R[X])=1 := by simp [digitDR,digitD]

/-- The normalized binary eigenpolynomial is the truncated expansion of
1/(1+X), with eigenvalue -1. -/
theorem binaryGeom_eigen (n : ℕ) (hn : 0<n) (h : (2:R)^n=0) :
    low n (zeroR 2 (binaryGeom (R:=R) n))=low n (-binaryGeom n) := by
  let G : R[X] := binaryGeom n
  let Y : R[X] := digitYR 2
  let Q : R[X] := G.comp Y
  let L : R[X] := 1+X
  have hL : L*G=1-(-X)^n := binaryGeom_mul n
  have hQ : L^2*Q=1-(-Y)^n := by
    have hh := congrArg (fun p:R[X] => p.comp Y) hL
    simp only [L,mul_comp,add_comp,one_comp,X_comp,sub_comp,pow_comp,neg_comp] at hh
    change (1+Y)*Q=1-(-Y)^n at hh
    have hY : 1+Y=L^2 := by rw [show Y=digitYR 2 from rfl,digitYR_two]; dsimp [L]; ring
    rwa [hY] at hh
  have hQ0 : Q.coeff 0=1 := by
    change (G.comp (digitYR 2)).coeff 0=1
    rw [compY_coeff_zero,binaryGeom_const n hn]
  have hdiv : X*Q.divX=Q-1 := by
    have hh := X_mul_divX_add Q
    rw [hQ0,C_1] at hh
    exact eq_sub_of_add_eq hh
  have hZ : zeroR 2 G=(2:R[X])*Q.divX+(3+X)*Q := by
    unfold zeroR
    rw [digitAR_two]
    rw [C_eq_natCast]
    simp only [Nat.cast_ofNat]
    rfl
  have hEq : X*(L^2*(zeroR 2 G+G)) =
      -(2+X*(3+X))*(-Y)^n-X*L*(-X)^n := by
    calc
      _ = 2*L^2*(X*Q.divX)+X*(3+X)*(L^2*Q)+X*L*(L*G) := by rw [hZ]; ring
      _ = 2*(L^2*Q-L^2)+X*(3+X)*(L^2*Q)+X*L*(L*G) := by rw [hdiv]; ring
      _ = _ := by rw [hQ,hL]; dsimp [L]; ring
  have hYdvd : (X^(n+1):R[X]) ∣ (-Y)^n := by
    rw [show -Y=(-1:R[X])*Y by ring,mul_pow]
    exact dvd_mul_of_dvd_right (Y_pow_dvd_extra 2 n h) _
  have hXdvd : (X^(n+1):R[X]) ∣ X*L*(-X)^n := by
    rw [show -(X:R[X])=(-1:R[X])*X by ring,mul_pow]
    refine ⟨L*(-1:R[X])^n,?_⟩
    rw [pow_succ]
    ring
  have hBig : (X^(n+1):R[X]) ∣ X*(L^2*(zeroR 2 G+G)) := by
    rw [hEq]
    exact dvd_sub (dvd_mul_of_dvd_right hYdvd _) hXdvd
  have hSmall : (X^n:R[X]) ∣ L^2*(zeroR 2 G+G) := by
    rw [X_pow_dvd_iff] at hBig ⊢
    intro i hi
    have hh := hBig (i+1) (by omega)
    rw [coeff_X_mul] at hh
    exact hh
  have hG : (X^n:R[X]) ∣ L*G-1 := by
    rw [hL,show (1:R[X])-(-X)^n-1=-(-X)^n by ring,
      show -(X:R[X])=(-1:R[X])*X by ring,mul_pow]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hGG : (X^n:R[X]) ∣ (L*G)^2-1 := by
    rw [show (L*G)^2-1=(L*G-1)*(L*G+1) by ring]
    exact dvd_mul_of_dvd_left hG _
  have h0 : (X^n:R[X]) ∣ G^2*(L^2*(zeroR 2 G+G)) :=
    dvd_mul_of_dvd_right hSmall _
  have h1 : (X^n:R[X]) ∣ ((L*G)^2-1)*(zeroR 2 G+G) :=
    dvd_mul_of_dvd_left hGG _
  have h2 := dvd_sub h0 h1
  have he : G^2*(L^2*(zeroR 2 G+G))-((L*G)^2-1)*(zeroR 2 G+G)=zeroR 2 G+G := by ring
  rw [he] at h2
  rw [low_eq_iff,sub_neg_eq_add]
  exact h2

def binaryH (n : ℕ) : Fin n→R := low n (binaryGeom n)

theorem binaryH0 (n : ℕ) (hn : 0<n) : binaryH (R:=R) n ⟨0,hn⟩=1 :=
  binaryGeom_const n hn

theorem binaryH_eigen (n : ℕ) (hn : 0<n) (h : (2:R)^n=0) :
    zeroT 2 n (binaryH (R:=R) n)=(-1:R) • binaryH n := by
  unfold binaryH
  rw [zeroT_low 2 n h,binaryGeom_eigen n hn h]
  ext i
  simp [low]


end EvenAry.Truncated
