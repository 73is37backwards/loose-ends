module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

namespace TwoAdicCommutator

/-- Matrix entries: top row modulo 16, bottom row modulo 8.
The top-right entry is even in all matrices below. -/
structure Mat where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr

def one : Mat := ⟨1,0,0,1⟩

def mul (A B : Mat) : Mat :=
  ⟨(A.a*B.a+A.b*B.c)%16,(A.a*B.b+A.b*B.d)%16,
   (A.c*B.a+A.d*B.c)%8,(A.c*B.b+A.d*B.d)%8⟩

/-- Adjugate times a modular inverse of the odd determinant. -/
def inv (A : Mat) : Mat :=
  let det := (A.a*A.d+256-A.b*A.c)%16
  let z := det^3%16
  ⟨(z*A.d)%16,(z*(16-A.b))%16,(z*(8-A.c))%8,(z*A.a)%8⟩

def digit (m j : ℕ) : Mat :=
  ⟨j%16,m%16,(j*(j-1)/2)%8,((m*(m+1)/2+4)+m*(j-1))%8⟩

def comm (A B : Mat) : Mat := mul (mul (mul A B) (inv A)) (inv B)

def Cmat (m u : ℕ) : Mat := comm (digit m 1) (digit m u)
def Dmat (m u : ℕ) : Mat := comm (digit m 1) (digit m ((m+16-u)%16))
def Kmat (m u : ℕ) : Mat := mul (Dmat m u) (inv (Cmat m u))

/-- The eight cases m≡2 mod8, u≡3 mod4; checks include actual inverse products
for the finite quotient matrices used to calculate commutators. -/
theorem table (i : Fin 2) (j : Fin 4) :
    let m := 2+8*i.val
    let u := 3+4*j.val
    let T := digit m 1
    let U := digit m u
    let V := digit m ((m+16-u)%16)
    let C := Cmat m u
    let K := Kmat m u
    mul T (inv T)=one ∧ mul (inv T) T=one ∧
    mul U (inv U)=one ∧ mul (inv U) U=one ∧
    mul V (inv V)=one ∧ mul (inv V) V=one ∧
    mul C (inv C)=one ∧ mul (inv C) C=one ∧
    C.a%4=3 ∧ C.b%8=4 ∧ C.c%4=0 ∧ C.d%4=3 ∧
    ((mul C C).a=1 ∨ (mul C C).a=9) ∧ (mul C C).b=8 ∧
    (mul C C).c=0 ∧ (mul C C).d=1 ∧
    (K.a=5 ∨ K.a=13) ∧ K.b=8 ∧ K.c=4 ∧ K.d=5 := by
  fin_cases i <;> fin_cases j <;> decide

end TwoAdicCommutator
