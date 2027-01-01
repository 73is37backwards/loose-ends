module

public import problems.kpz_busemann_petty_ovr.lean.High

@[expose] public section

open scoped ENNReal BigOperators
open Set MeasureTheory

namespace KPZ

theorem inner_cube_radius_nonneg {n : ℕ} (hn : 0 < n) :
    0 ≤ (1 : ℝ) - 1/(4*(n:ℝ)) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : (1:ℝ)/(4*(n:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem inner_cube_power {n : ℕ} (hn : 0 < n) :
    (3/4:ℝ) ≤ (1 - 1/(4*(n:ℝ)))^n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hb := one_add_mul_sub_le_pow (a := 1 - 1/(4*(n:ℝ)))
    (by linarith [inner_cube_radius_nonneg hn]) n
  convert hb using 1
  field_simp
  ring

theorem mass_high_ge_half_given_volumes {n : ℕ} (hn : 0 < n)
    (hcv : volume (cube n (1 - 1/(4*(n:ℝ)))) =
      ENNReal.ofReal ((2*(1 - 1/(4*(n:ℝ))))^n))
    (hbv : volume (ball n 4) ≤ ENNReal.ofReal ((2:ℝ)^n/4)) :
    ENNReal.ofReal (1/2) ≤ mass (high n) (cube n 1) := by
  let r : ℝ := 1 - 1/(4*(n:ℝ))
  let A : Set (E n) := cube n r \ ball n 4
  have hAmeas : MeasurableSet A := (measurableSet_cube n r).diff measurableSet_closedBall
  have hrle : r ≤ 1 := by exact sub_le_self _ (by positivity)
  have hsub : A ⊆ cube n 1 := by
    intro x hx i
    exact (hx.1 i).trans hrle
  have hcube : ENNReal.ofReal ((3/4:ℝ)*2^n) ≤ volume (cube n r) := by
    change ENNReal.ofReal ((3/4:ℝ)*2^n) ≤ volume (cube n (1 - 1/(4*(n:ℝ))))
    rw [hcv, mul_pow, mul_comm ((2:ℝ)^n)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inner_cube_power hn) (by positivity))
  have hA : ENNReal.ofReal ((2:ℝ)^n/2) ≤ volume A := by
    calc
      _ = ENNReal.ofReal ((3/4:ℝ)*2^n) - ENNReal.ofReal ((2:ℝ)^n/4) := by
        rw [← ENNReal.ofReal_sub _ (by positivity)]
        congr 1
        ring
      _ ≤ volume (cube n r) - volume (ball n 4) := tsub_le_tsub hcube hbv
      _ ≤ volume A := le_measure_sdiff
  have hplat : mass (high n) A = ENNReal.ofReal (1/(2:ℝ)^n) * volume A := by
    unfold mass
    rw [← setLIntegral_const]
    apply setLIntegral_congr_fun hAmeas
    intro x hx
    change ENNReal.ofReal (high n x) = ENNReal.ofReal (1/(2:ℝ)^n)
    rw [high_plateau hn hx.1 hx.2]
  calc
    _ = ENNReal.ofReal (1/(2:ℝ)^n) * ENNReal.ofReal ((2:ℝ)^n/2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ ≤ ENNReal.ofReal (1/(2:ℝ)^n) * volume A := by gcongr
    _ = mass (high n) A := hplat.symm
    _ ≤ _ := lintegral_mono_set hsub

end KPZ
