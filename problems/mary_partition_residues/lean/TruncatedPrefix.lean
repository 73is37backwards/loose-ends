module

public import problems.mary_partition_residues.lean.MaryPrefixPoly
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset
open scoped Polynomial

variable {R : Type*} [CommRing R]

/-- First n coefficients of a polynomial. -/
def low (n : ℕ) (p : R[X]) : Fin n → R := fun i => p.coeff i

/-- Reconstruct the polynomial of degree less than n. -/
def lift {n : ℕ} (v : Fin n → R) : R[X] := ∑ i, C (v i)*X^(i:ℕ)

theorem low_lift {n : ℕ} (v : Fin n → R) : low n (lift v) = v := by
  ext i
  simp only [low,lift,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    have hji : (j:ℕ) ≠ (i:ℕ) := fun h => hj (Fin.ext h)
    simp [Ne.symm hji]
  · simp

theorem low_eq_iff (n : ℕ) (p q : R[X]) :
    low n p = low n q ↔ X^n ∣ p-q := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h i hi
    have h' := congrFun h ⟨i,hi⟩
    exact sub_eq_zero.mpr h'
  · intro h
    funext i
    exact sub_eq_zero.mp (h i i.isLt)

def digitAR (m : ℕ) : R[X] := (digitA m).map (Int.castRingHom R)
def digitDR (m : ℕ) : R[X] := (digitD m).map (Int.castRingHom R)
def digitYR (m : ℕ) : R[X] := (digitY m).map (Int.castRingHom R)

theorem digitYR_factor (m : ℕ) : (digitYR m : R[X]) = X*digitDR m := by
  unfold digitYR digitDR
  rw [digitY_factor,Polynomial.map_mul,map_X]

theorem digitDR_coeff_zero (m : ℕ) : (digitDR m : R[X]).coeff 0 = (m:R) := by
  simp [digitDR,coeff_map,digitD_coeff_zero]

theorem digitAR_coeff_zero (m : ℕ) : (digitAR m : R[X]).coeff 0 = (tri m:R) := by
  simp [digitAR,coeff_map,digitA_coeff_zero]

theorem Y_pow_dvd_extra (m n : ℕ) (h : (m:R)^n=0) :
    (X^(n+1):R[X]) ∣ (digitYR m)^n := by
  have hd : (X:R[X]) ∣ (digitDR m)^n := by
    rw [← pow_one (X:R[X]),X_pow_dvd_iff]
    intro i hi
    have : i=0 := by omega
    subst i
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,digitDR_coeff_zero,h]
  obtain ⟨v,hv⟩ := hd
  refine ⟨v,?_⟩
  rw [digitYR_factor,mul_pow,hv,pow_succ,mul_assoc]

def zeroR (m : ℕ) (p : R[X]) : R[X] :=
  C (m:R)*(p.comp (digitYR m)).divX+digitAR m*(p.comp (digitYR m))

theorem zeroR_sub (m : ℕ) (p q : R[X]) : zeroR m (p-q)=zeroR m p-zeroR m q := by
  unfold zeroR
  rw [sub_comp]
  have hdiv : ((p.comp (digitYR m))-(q.comp (digitYR m))).divX =
    (p.comp (digitYR m)).divX-(q.comp (digitYR m)).divX := by ext i; simp [coeff_divX]
  rw [hdiv,mul_sub,mul_sub]
  ring

theorem zeroR_add (m : ℕ) (p q : R[X]) : zeroR m (p+q)=zeroR m p+zeroR m q := by
  unfold zeroR
  rw [add_comp,divX_add,mul_add,mul_add]
  ring

theorem zeroR_smul (m : ℕ) (a : R) (p : R[X]) :
    zeroR m (a • p)=a • zeroR m p := by
  rw [← C_mul',zeroR]
  rw [mul_comp,C_comp,divX_C_mul,← C_mul',zeroR,mul_add]
  ring

theorem zeroR_dvd (m n : ℕ) (h : (m:R)^n=0) (p : R[X])
    (hp : X^n ∣ p) : X^n ∣ zeroR m p := by
  obtain ⟨v,rfl⟩ := hp
  have hd : X^(n+1) ∣ ((X^n*v).comp (digitYR m)) := by
    rw [mul_comp,pow_comp,X_comp]
    exact dvd_mul_of_dvd_left (Y_pow_dvd_extra m n h) _
  have hd' : X^n ∣ ((X^n*v).comp (digitYR m)).divX := by
    rw [X_pow_dvd_iff] at hd ⊢
    intro i hi
    rw [coeff_divX]
    exact hd (i+1) (by omega)
  have he : X^n ∣ ((X^n*v).comp (digitYR m)) :=
    dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hd
  unfold zeroR
  exact dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right he _)

theorem zeroR_low (m n : ℕ) (h : (m:R)^n=0) (p q : R[X])
    (hp : low n p=low n q) : low n (zeroR m p)=low n (zeroR m q) := by
  rw [low_eq_iff] at hp ⊢
  rw [← zeroR_sub]
  exact zeroR_dvd m n h (p-q) hp

def zeroT (m n : ℕ) (v : Fin n→R) : Fin n→R := low n (zeroR m (lift v))

theorem zeroT_low (m n : ℕ) (h : (m:R)^n=0) (p : R[X]) :
    zeroT m n (low n p)=low n (zeroR m p) := by
  unfold zeroT
  exact zeroR_low m n h _ _ (low_lift _)

theorem low_add (n : ℕ) (p q : R[X]) : low n (p+q)=low n p+low n q := by
  ext i; simp [low]

theorem low_smul (n : ℕ) (a : R) (p : R[X]) : low n (a • p)=a • low n p := by
  ext i; simp [low]

theorem zeroT_linear (m n : ℕ) (h : (m:R)^n=0) :
    ∃ T : (Fin n→R) →ₗ[R] (Fin n→R), ∀ v, T v=zeroT m n v := by
  refine ⟨{ toFun:=zeroT m n, map_add':=?_, map_smul':=?_ },fun v=>rfl⟩
  · intro u v
    rw [← low_lift u,← low_lift v,← low_add,zeroT_low m n h,zeroR_add,low_add,
      ← zeroT_low m n h,← zeroT_low m n h]
  · intro a v
    rw [← low_lift v,← low_smul,zeroT_low m n h,zeroR_smul,low_smul,
      ← zeroT_low m n h]
    rfl

theorem low_mul_left (n : ℕ) (p q a : R[X]) (h : low n p=low n q) :
    low n (a*p)=low n (a*q) := by
  rw [low_eq_iff] at h ⊢
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right h _

def digitT (m n r : ℕ) (x : R) (v : Fin n→R) (hn : 0<n) : Fin n→R :=
  low n ((1+X)^r*zeroR m (lift v)+ C x*digitAR r+
      C ((m:R)*v ⟨0,hn⟩)*digitDR r)

theorem digitT_low (m n r : ℕ) (h : (m:R)^n=0) (hn : 0<n) (x : R) (p : R[X]) :
    digitT m n r x (low n p) hn =
      low n ((1+X)^r*zeroR m p+C x*digitAR r+C ((m:R)*p.coeff 0)*digitDR r) := by
  unfold digitT
  rw [low_add,low_add,low_add,low_add]
  rw [low_mul_left _ _ _ _ (zeroR_low m n h _ _ (low_lift _))]
  rfl

theorem map_divX_int (p : ℤ[X]) :
    p.divX.map (Int.castRingHom R)=(p.map (Int.castRingHom R)).divX := by
  ext i
  simp [coeff_divX,coeff_map]

theorem map_zeroR (m : ℕ) (p : ℤ[X]) :
    (polyZero m p).map (Int.castRingHom R)=zeroR m (p.map (Int.castRingHom R)) := by
  unfold polyZero zeroR digitAR digitYR
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_divX_int,map_comp]
  simp

/-- Exact projected finite state obtained from the literal integer prefix polynomial. -/
def actual (B : ℕ→ℕ) (n t : ℕ) : Fin n→R :=
  low n ((PolyPrefix B t).map (Int.castRingHom R))

theorem actual_zero {m : ℕ} {B : ℕ→ℕ} (hm : 2≤m)
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (n : ℕ) (h : (m:R)^n=0) (t : ℕ) :
    actual (R:=R) B n (m*t)=zeroT m n (actual B n t) := by
  rw [actual,polyPrefix_zero hm hstep,map_zeroR,← zeroT_low m n h,actual]

theorem actual_digit {m : ℕ} {B : ℕ→ℕ} (hm : 2≤m)
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (n : ℕ) (h : (m:R)^n=0) (hn : 0<n) (t r : ℕ) (hr : r≤m) :
    actual B n (m*t+r)=digitT m n r (B t:R) (actual B n t) hn := by
  unfold actual
  rw [digitT_low m n r h hn,polyPrefix_digit hm hstep t r hr,
    polyPrefix_zero hm hstep, Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_C,Polynomial.map_C,map_zeroR]
  simp [digitAR,digitDR,coeff_map,polyPrefix_coeff_zero]

end EvenAry.Truncated
