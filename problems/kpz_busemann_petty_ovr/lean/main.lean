module

public import problems.kpz_busemann_petty_ovr.lean.Assemble
public import problems.kpz_busemann_petty_ovr.lean.Low

@[expose] public section

open scoped ENNReal InnerProductSpace
open Set MeasureTheory

namespace KPZ

/-- Fixed cube and ball, sign-invariant common density, and a mass ratio
of order the square root of the dimension. The sole non-formalized
input is the explicitly stated (weakened) Ball cube-section inequality. -/
theorem square_counterexample (hs : BallCubeSlicing) (m : ℕ) (hm : 0 < m) :
    ∃ f : E (dim m) → ℝ, CubeCounterexample m (lowC * (m:ℝ)) f := by
  obtain ⟨h, hc, h0, hu, hK, hOutside, hL0, hL1, hSec⟩ := exists_low m hm
  exact square_from_low hs m hm hc h0 hu hK hOutside hL0 hL1
    (mul_pos lowC_pos (Nat.cast_pos.mpr hm)) hSec

/-- No absolute coefficient times the outer-volume-ratio distance can
bound the reversed mass ratio. The enclosing intersection ball in
CubeCounterexample has volume at most 3^n times the cube's volume. -/
theorem no_absolute_multiplier (hs : BallCubeSlicing) (C : ℝ) (hC : 0 ≤ C) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : E (dim m) → ℝ,
      CubeCounterexample m (lowC * (m:ℝ)) f ∧
      ENNReal.ofReal (3*C) * mass f (ball (dim m) 3) < mass f (cube (dim m) 1) := by
  obtain ⟨m, hmgt⟩ := exists_nat_gt (6*C/lowC + 1)
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero] at hmgt
    have hh : 0 ≤ 6*C/lowC := div_nonneg (mul_nonneg (by norm_num) hC) lowC_pos.le
    linarith
  have hdiv : 6*C/lowC < (m:ℝ) := by linarith
  have hmul := (div_lt_iff₀ lowC_pos).mp hdiv
  have hlt : 3*C < lowC*(m:ℝ)/2 := by nlinarith
  obtain ⟨f, hf⟩ := square_counterexample hs m hm
  have hLfin : mass f (ball (dim m) 3) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf.ballMassUpper
  refine ⟨m, hm, f, hf, ?_⟩
  refine lt_of_lt_of_le ?_ hf.ratio
  exact ENNReal.mul_lt_mul_left hf.ballMassPositive.ne' hLfin
    ((ENNReal.ofReal_lt_ofReal_iff (div_pos (mul_pos lowC_pos (Nat.cast_pos.mpr hm)) (by norm_num))).mpr hlt)

end KPZ
