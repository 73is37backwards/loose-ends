module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

/-- The expected scaled axial coordinate of the Ornstein--Uhlenbeck process. -/
def deterministicX (x t : ℝ) : ℝ := x * Real.exp (-t)

/-- The expected scaled squared radial coordinate of the Ornstein--Uhlenbeck process. -/
def deterministicQ (r t : ℝ) : ℝ :=
  1 + (r ^ 2 - 1) * Real.exp (-2 * t)


end OrnsteinUhlenbeckTorsion
