module

public import problems.mary_partition_residues.lean.TruncatedPrefix
public import problems.mary_partition_residues.lean.FiniteProjection

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset

abbrev State (m d n : ℕ) := ZMod (m*d) × (Fin n → ZMod d)

/-- Add m times a residue modulo d into the first coordinate modulo md. -/
def mulLift (m d : ℕ) (x : ZMod d) : ZMod (m*d) := (m*x.val : ℕ)

theorem mulLift_natCast (m d a : ℕ) : mulLift m d (a:ZMod d) = (m*a : ℕ) := by
  unfold mulLift
  rw [ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq a d).mul_left' m

theorem mulLift_add (m d : ℕ) [NeZero d] (a b : ZMod d) :
    mulLift m d (a+b)=mulLift m d a+mulLift m d b := by
  obtain ⟨x,rfl⟩ := ZMod.natCast_zmod_surjective a
  obtain ⟨y,rfl⟩ := ZMod.natCast_zmod_surjective b
  rw [← Nat.cast_add,mulLift_natCast,mulLift_natCast,mulLift_natCast,mul_add,Nat.cast_add]

theorem mulLift_zero (m d : ℕ) : mulLift m d 0=0 := by
  simpa using mulLift_natCast m d 0

def reduce (m d : ℕ) : ZMod (m*d) →+* ZMod d :=
  ZMod.castHom (dvd_mul_left d m) (ZMod d)

def step (m d n r : ℕ) (hn : 0<n) (s : State m d n) : State m d n :=
  (((r+1:ℕ):ZMod (m*d))*s.1+mulLift m d (s.2 ⟨0,hn⟩),
   digitT m n r (reduce m d s.1) s.2 hn)

theorem step_zero_second (m d n : ℕ) (hn : 0<n) (s : State m d n) :
    (step m d n 0 hn s).2=zeroT m n s.2 := by
  simp [step,digitT,zeroT,digitAR,digitDR,digitA,digitD]

theorem step_zero_first (m d n : ℕ) (hn : 0<n) (s : State m d n) :
    (step m d n 0 hn s).1=s.1+mulLift m d (s.2 ⟨0,hn⟩) := by simp [step]

theorem lift_add {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n→R) :
    lift (a+b)=lift a+lift b := by
  unfold lift
  simp only [Pi.add_apply, map_add,add_mul,sum_add_distrib]

theorem lift_zero {R : Type*} [CommRing R] (n : ℕ) :
    lift (0:Fin n→R)=0 := by simp [lift]

theorem zeroR_zero {R : Type*} [CommRing R] (m : ℕ) : zeroR m (0:R[X])=0 := by simp [zeroR,divX_zero]

theorem digitT_add {R : Type*} [CommRing R] (m n r : ℕ) (hn : 0<n)
    (x y : R) (a b : Fin n→R) :
    digitT m n r (x+y) (a+b) hn=digitT m n r x a hn+digitT m n r y b hn := by
  unfold digitT
  rw [lift_add,zeroR_add]
  simp only [Pi.add_apply,mul_add,map_add,add_mul,low_add]
  abel

theorem digitT_zero {R : Type*} [CommRing R] (m n r : ℕ) (hn : 0<n) :
    digitT m n r (0:R) (0:Fin n→R) hn=0 := by
  simp [digitT,lift_zero,zeroR_zero]
  ext i
  simp [low]

theorem step_add (m d n r : ℕ) [NeZero d] (hn : 0<n) (s t : State m d n) :
    step m d n r hn (s+t)=step m d n r hn s+step m d n r hn t := by
  unfold step
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,mulLift_add,map_add,digitT_add]
  ext
  · simp only [Prod.fst_add]
    abel
  · rfl

theorem step_map_zero (m d n r : ℕ) (hn : 0<n) :
    step m d n r hn 0=0 := by simp [step,mulLift_zero,digitT_zero]

def stepHom (m d n r : ℕ) [NeZero d] (hn : 0<n) : State m d n →+ State m d n where
  toFun := step m d n r hn
  map_zero' := step_map_zero m d n r hn
  map_add' := step_add m d n r hn

def actualState (m d n : ℕ) (B : ℕ→ℕ) (t : ℕ) : State m d n :=
  ((B t : ℕ),actual B n t)

theorem actual_coeff_zero {R : Type*} [CommRing R] (B : ℕ→ℕ) (n : ℕ)
    (hn : 0<n) (t : ℕ) :
    actual (R:=R) B n t ⟨0,hn⟩ = (Prefix B t:R) := by
  simp [actual, low, coeff_map, polyPrefix_coeff_zero]

theorem actualState_digit {m : ℕ} {B : ℕ→ℕ} (hm : 2≤m)
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (d n : ℕ) (h : (m:ZMod d)^n=0) (hn : 0<n) (t r : ℕ) (hr : r<m) :
    actualState m d n B (m*t+r)=step m d n r hn (actualState m d n B t) := by
  unfold actualState step
  congr 1
  · change (B (m*t+r):ZMod (m*d)) = ((r+1:ℕ):ZMod (m*d))*(B t:ℕ)+mulLift m d (actual B n t ⟨0,hn⟩)
    rw [EvenAry.digit hm hstep t r hr,actual_coeff_zero,mulLift_natCast]
    push_cast
    ring
  · change actual B n (m*t+r) = digitT m n r (reduce m d (B t:ZMod (m*d))) (actual B n t) hn
    rw [actual_digit hm hstep n h hn t r (by omega),map_natCast]

theorem actualState_zero {m : ℕ} {B : ℕ→ℕ} (hm : 2≤m)
    (hstep : ∀ t,B (t+1)=B t+B ((t+1)/m))
    (d n : ℕ) (h : (m:ZMod d)^n=0) (hn : 0<n) (t : ℕ) :
    actualState m d n B (m*t)=step m d n 0 hn (actualState m d n B t) := by
  simpa using actualState_digit hm hstep d n h hn t 0 (by omega)

end EvenAry.Truncated
