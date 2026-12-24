module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SimplexShadow.RationalWitness

/-- Dimension-three simplex envelope volume expression in the parameter a. -/
noncomputable def tetrahedralRatio (a : ℝ) : ℝ :=
  3 * (max (1 - 4*a) 0)^3 - 2 * (max (1 - 8*a) 0)^3

/-- Chen's tetrahedral interpolation polynomial. -/
noncomputable def interpolation (a : ℝ) : ℝ :=
  (1 + 15*a + 3*a^2 - 11*a^3)/8

theorem candidate_eq : tetrahedralRatio (1/32) = 597/512 := by
  norm_num [tetrahedralRatio, max_def]

theorem proposed_eq :
    interpolation ((1 + 2 * Real.sqrt 14)/11) =
      (36 + 28 * Real.sqrt 14)/121 := by
  have h : Real.sqrt (14:ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  unfold interpolation
  nlinarith [congrArg (fun z : ℝ => z * Real.sqrt 14) h]

theorem rational_strictly_greater :
    (36 + 28 * Real.sqrt 14)/121 < (597:ℝ)/512 := by
  have hs : Real.sqrt (14:ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt (14:ℝ) < 53805/14336 := by
    by_contra! h
    have hpos : (0 : ℝ) < 53805/14336 := by norm_num
    nlinarith [mul_self_le_mul_self (le_of_lt hpos) h]
  linarith

theorem rational_witness :
    interpolation ((1 + 2 * Real.sqrt 14)/11) < tetrahedralRatio (1/32) := by
  rw [proposed_eq, candidate_eq]
  exact rational_strictly_greater

#print axioms rational_witness
end SimplexShadow.RationalWitness
