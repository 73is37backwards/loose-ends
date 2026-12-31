module
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
@[expose] public section
open scoped BigOperators

namespace AleskerMoment.GenericWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def a (i : ℕ) : ℤ := ([0,1,-4,4,-1,-3,-5] : List ℤ)[i]?.getD 0
def b (i : ℕ) : ℤ := ([-4,2,2,-4,0,5,-3] : List ℤ)[i]?.getD 0
def w (i : ℕ) : ℤ := ([4,-2,-1,1,3,-2,-1] : List ℤ)[i]?.getD 0

def det (i j k : ℕ) : ℤ :=
  a j * b k - a k * b j - a i * (b k-b j) + b i*(a k-a j)

def resid (i j k l : ℕ) : ℤ :=
  w l*det i j k-w i*det l j k-w j*det i l k-w k*det i j l

def signI (x : ℤ) : ℤ := if x<0 then -1 else if x=0 then 0 else 1

def complement (i j k : ℕ) : Finset ℕ :=
  (Finset.range 7).filter fun l=>l≠i ∧ l≠j ∧ l≠k

def signedDet (i j k : ℕ) : ℤ :=
  if i<j ∧ j<k then
    (Int.natAbs (det i j k):ℤ)*
      ∏ l∈complement i j k, signI (resid i j k l*det i j k)
  else 0

def witnessSum : ℤ :=
  ∑ i∈Finset.range 7, ∑ j∈Finset.range 7, ∑ k∈Finset.range 7, signedDet i j k

theorem exact_directional_sum : witnessSum = -2 := by decide

def dot (M : ℤ) (i j : ℕ) : ℤ := M^2+a i*a j+b i*b j

def haf (M : ℤ) (i j k : ℕ) : ℤ :=
  match (List.range 7).filter (fun l => l != i && l != j && l != k) with
  | [u,v,s,t] => dot M u v*dot M s t + dot M u s*dot M v t + dot M u t*dot M v s
  | _ => 0

def radialCoeff (M : ℤ) : ℤ :=
  64*M*(∑ i∈Finset.range 7, ∑ j∈Finset.range 7, ∑ k∈Finset.range 7,
    signedDet i j k*haf M i j k)

theorem exact_radial_coefficient : radialCoeff 16 = -28426240 := by decide

theorem exact_generic_minors :
    ∀ i j k : Fin 7, i < j → j < k → det i j k ≠ 0 := by decide

theorem exact_generic_residual :
    ∀ i j k l : Fin 7, i < j → j < k → l ≠ i → l ≠ j → l ≠ k → det i j k ≠ 0 → resid i j k l ≠ 0 := by
  decide

#print axioms exact_directional_sum
#print axioms exact_radial_coefficient
#print axioms exact_generic_minors
#print axioms exact_generic_residual
end AleskerMoment.GenericWitness
