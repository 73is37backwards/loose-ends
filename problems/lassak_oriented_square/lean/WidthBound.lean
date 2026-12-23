module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

set_option warningAsError true
@[expose] public section

namespace LassakWidth

/-- The factor bounding the sum of perpendicular projection widths
of any triangle by its diameter. -/
noncomputable def C : ℝ := (Real.sqrt 3 + 1) / Real.sqrt 2

lemma C_pos : 0 < C := by
  unfold C
  positivity

/-- Two sides of a triangle meeting at the origin. -/
theorem corner_bound (a b c d D : ℝ)
    (hD : 0 ≤ D)
    (h₁ : a^2 + b^2 ≤ D^2)
    (h₂ : c^2 + d^2 ≤ D^2)
    (h₃ : (a-c)^2 + (b-d)^2 ≤ D^2) :
    a + d ≤ C * D := by
  let r := (a+b+c+d) / Real.sqrt 2
  let s := (a-b-c+d) / Real.sqrt 2
  let t := Real.sqrt 3
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t^2 = 3 := by dsimp [t]; exact Real.sq_sqrt (by norm_num)
  have ht1 : 1 ≤ t := by nlinarith
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h2sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : r * Real.sqrt 2 = a+b+c+d := by dsimp [r]; field_simp
  have hs : s * Real.sqrt 2 = a-b-c+d := by dsimp [s]; field_simp
  have hrr : 2*r^2 = (a+b+c+d)^2 := by
    calc
      2*r^2 = (r*Real.sqrt 2)^2 := by rw [mul_pow, h2sq]; ring
      _ = _ := by rw [hr]
  have hss : 2*s^2 = (a-b-c+d)^2 := by
    calc
      2*s^2 = (s*Real.sqrt 2)^2 := by rw [mul_pow, h2sq]; ring
      _ = _ := by rw [hs]
  have hrs : r^2+s^2 ≤ 4*D^2 := by
    nlinarith only [h₁, h₂, hrr, hss, sq_nonneg (a + c - b - d),
      sq_nonneg (a - c + b - d)]
  have hs2 : s^2 ≤ D^2 := by nlinarith only [h₃, hss, sq_nonneg (a-c+b-d)]
  have hsD : s ≤ D := by nlinarith
  have htR : (t*r)^2 = 3*r^2 := by rw [mul_pow, ht2]
  have htS : (t*s)^2 = 3*s^2 := by rw [mul_pow, ht2]
  have hcs : (t*r+s)^2 ≤ 16*D^2 := by
    nlinarith only [hrs, htR, htS, sq_nonneg (r-t*s)]
  have hlin : t*r+s ≤ 4*D := by nlinarith
  have hmul := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hsD)
  have hfinal : t*(r+s) ≤ (t+3)*D := by nlinarith only [hlin, hmul]
  have htarget : r+s ≤ (t+1)*D := by
    apply le_of_mul_le_mul_left ?_ ht
    calc
      t*(r+s) ≤ (t+3)*D := hfinal
      _ = t*((t+1)*D) := by rw [← ht2]; ring
  have hsum : (r+s)*Real.sqrt 2 = 2*(a+d) := by nlinarith only [hr,hs]
  have hprod : (r+s)*Real.sqrt 2 ≤ ((t+1)*D)*Real.sqrt 2 :=
    mul_le_mul_of_nonneg_right htarget h2.le
  unfold C
  have hh : ((t+1)*D)*Real.sqrt 2 = 2*(((t+1)*D)/Real.sqrt 2) := by
    have hh2 : Real.sqrt 2 = 2 / Real.sqrt 2 := by
      apply (eq_div_iff h2.ne').2
      nlinarith only [h2sq]
    calc
      _ = ((t+1)*D)*(2/Real.sqrt 2) := congrArg (fun x => ((t+1)*D)*x) hh2
      _ = _ := by ring
  change a+d ≤ (t+1)/Real.sqrt 2*D
  rw [div_mul_eq_mul_div]
  linarith only [hprod, hsum, hh]

end LassakWidth
