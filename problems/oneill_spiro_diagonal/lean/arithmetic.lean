module

public import Mathlib.Tactic

/-! Final arithmetic isolated from the finite incidence bounds, with every statistic
normalized by the corresponding power of n and z = 1/n. -/

@[expose] public section

namespace ConvexDiagonal

theorem finite_gap_arithmetic
    (z E B M A U I K R : ℝ)
    (hz : 0 ≤ z) (hz' : z ≤ 1 / 1000000000000)
    (hu : 0 ≤ U) (elo : (1-z)/6 ≤ E)
    (bad : B ≤ (1-z)*E - (1-z)*(1-2*z)/6)
    (mix : M ≤ B)
    (active : (1-z)*(1-2*z)/6-E*z-(1/100+z) ≤ A)
    (paths : A*U/160000 ≤ 2*M)
    (inactive : I ≤ 1/100+z+U)
    (exceptional : K ≤ z+3*I+3*B)
    (repetition : R = 3*E-(1-z)/2+I)
    (cover : E ≤ K+R) :
    1/6 + 1/1000000000000 < E := by
  by_contra! e
  have zle : z ≤ 1 := by linarith
  have epos : 0 ≤ E := by linarith
  have ele : E ≤ 1 := by linarith
  have bez : E*z ≤ z := by nlinarith [mul_nonneg (sub_nonneg.mpr ele) hz]
  have blossom : B ≤ 2/1000000000000 := by
    nlinarith [mul_nonneg hz epos, sq_nonneg z]
  have many : 1/10 ≤ A := by nlinarith [sq_nonneg z]
  have few : U ≤ 7/1000000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr many) hu]
  have sparse : I ≤ 12/1000 := by linarith
  have ef : K ≤ 37/1000 := by linarith
  have rf : R ≤ 13/1000 := by linarith
  linarith

end ConvexDiagonal
