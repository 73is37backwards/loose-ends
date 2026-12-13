module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import problems.zarankiewicz_rl_14x4.lean.activation

/-!
# A four-coordinate invariant for pair activation

Each row has four rational coordinates. Equality of signless exterior
coefficients along a pair is expressed using the four clauses below.
We require only the vanishing, not the sign, of a determinant.
-/

@[expose] public section

namespace ZarankiewiczRL


noncomputable section

open Finset Module
variable {m : ℕ}

abbrev Arrow (m : ℕ) := Cell m → ℚ

structure Agree (F : Arrow m) (x y : Cell m) : Prop where
  vertical : x.2 = y.2 → ∀ c, c ≠ x.2 → F (x.1,c) = F (y.1,c)
  left : x.2 ≠ y.2 → ∀ c, c ≠ x.2 → c ≠ y.2 → F (x.1,c) = 0
  right : x.2 ≠ y.2 → ∀ c, c ≠ x.2 → c ≠ y.2 → F (y.1,c) = 0
  exchange : x.2 ≠ y.2 → F (x.1,y.2) = F (y.1,x.2)

def Collinear (F : Arrow m) : Prop :=
  ∀ i j a b, F (i,a) * F (j,b) = F (i,b) * F (j,a)

variable {F : Arrow m} {x y : Cell m}

theorem Agree.symm (p : Agree F x y) : Agree F y x :=
  ⟨fun e c h => (p.vertical e.symm c (e ▸ h)).symm,
   fun e c a b => p.right (Ne.symm e) c b a,
   fun e c a b => p.left (Ne.symm e) c b a,
   fun e => (p.exchange (Ne.symm e)).symm⟩

end

end ZarankiewiczRL
