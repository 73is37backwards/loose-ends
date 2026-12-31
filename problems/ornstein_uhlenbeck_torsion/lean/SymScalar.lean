module
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimScalar

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

/-- Squared radial margin in the centered double cone. The deterministic axial
coordinate is nonnegative for each of the three starts. -/
def symDeterministicGap (x t : ℝ) : ℝ :=
  (999 / 1000 - deterministicX x t) ^ 2 - deterministicQ 0 t

def symConeGap (x z : ℝ) : ℝ :=
  (999 / 1000 - x * z) ^ 2 - (1 - z ^ 2)

theorem symDeterministicGap_eq (x t : ℝ) :
    symDeterministicGap x t = symConeGap x (Real.exp (-t)) := by
  have hex : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold symDeterministicGap symConeGap deterministicX deterministicQ
  rw [hex]
  ring

theorem sym_deterministicX_bounds {x t : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 5) (ht : 0 ≤ t) :
    0 ≤ deterministicX x t ∧ deterministicX x t ≤ 1 / 5 := by
  unfold deterministicX
  have hz0 := (Real.exp_pos (-t)).le
  have hz1 := Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)
  exact ⟨mul_nonneg hx0 hz0, (mul_le_mul_of_nonneg_left hz1 hx0).trans (by simpa using hx1)⟩

private theorem sym_exp_neg_one_lb :
    (3678 / 10000 : ℝ) ≤ Real.exp (-1) := by
  have he := Real.exp_bound (x := -1) (by norm_num) (n := 12) (by norm_num)
  rw [abs_le] at he
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith [he.1, he.2]

private theorem sym_exp_neg_three_lb :
    (4975 / 100000 : ℝ) ≤ Real.exp (-3) := by
  have h : Real.exp (-3) = Real.exp (-1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  exact (show (4975/100000:ℝ) ≤ (3678/10000)^3 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) sym_exp_neg_one_lb 3)

private theorem sym_exp_neg_nine_tenths_lb :
    (4065 / 10000 : ℝ) ≤ Real.exp (-(9/10:ℝ)) := by
  have he := Real.exp_bound (x := -(9/10:ℝ)) (by norm_num) (n := 12) (by norm_num)
  rw [abs_le] at he
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith [he.1, he.2]

private theorem sym_exp_neg_eight_fifths :
    (2018 / 10000 : ℝ) ≤ Real.exp (-(8/5:ℝ)) ∧
    Real.exp (-(8/5:ℝ)) ≤ 2020 / 10000 := by
  have he := Real.exp_bound (x := -(4/5:ℝ)) (by norm_num) (n := 12) (by norm_num)
  rw [abs_le] at he
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hlo : (4493/10000:ℝ) ≤ Real.exp (-(4/5:ℝ)) := by linarith [he.1, he.2]
  have hhi : Real.exp (-(4/5:ℝ)) ≤ 4494/10000 := by linarith [he.1, he.2]
  have h : Real.exp (-(8/5:ℝ)) = Real.exp (-(4/5:ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  exact ⟨(show (2018/10000:ℝ) ≤ (4493/10000)^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hlo 2),
    (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2).trans (by norm_num)⟩

/-- The center reference path is strictly inside through time three. -/
theorem sym_center_margin {t : ℝ} (_ht : 0 ≤ t) (hupper : t ≤ 3) :
    1 / 10000 < symDeterministicGap 0 t := by
  rw [symDeterministicGap_eq]
  have hz : (4975/100000:ℝ) ≤ Real.exp (-t) :=
    sym_exp_neg_three_lb.trans (Real.exp_le_exp.mpr (by linarith))
  unfold symConeGap
  have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 4975/100000 by norm_num) hz 2
  norm_num at hh
  norm_num
  linarith

/-- The third reference path is strictly inside through time nine tenths. -/
theorem sym_right_margin {t : ℝ} (_ht : 0 ≤ t) (hupper : t ≤ 9 / 10) :
    1 / 10000 < symDeterministicGap (1/5) t := by
  rw [symDeterministicGap_eq]
  set z := Real.exp (-t)
  have hz : (4065/10000:ℝ) ≤ z :=
    sym_exp_neg_nine_tenths_lb.trans (Real.exp_le_exp.mpr (by linarith))
  unfold symConeGap
  have hh : 0 ≤ (z-4065/10000) * (26/25*(z+4065/10000)-999/2500) := by
    apply mul_nonneg (by linarith)
    linarith
  nlinarith [hh]

/-- At time eight fifths the middle reference path is strictly outside. -/
theorem sym_mid_margin :
    symDeterministicGap (1/10) (8/5) < -1 / 10000 := by
  rw [symDeterministicGap_eq]
  set z := Real.exp (-(8/5:ℝ))
  have hzlo : (2018/10000:ℝ) ≤ z := sym_exp_neg_eight_fifths.1
  have hzhi : z ≤ 2020/10000 := sym_exp_neg_eight_fifths.2
  unfold symConeGap
  have hh : z^2 ≤ (2020/10000:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) hzhi 2
  nlinarith [hh]

/-- The actual gap differs from the reference margin by at most four times the
coordinate tolerance. The axial absolute value is handled by its reverse
triangle inequality; in particular this works for the center start. -/
theorem sym_gap_error {a b s q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/5)
    (hs : |s-a| ≤ 1/100000) (hq : |q-b| ≤ 1/100000) :
    |((999/1000-|s|)^2-q)-((999/1000-a)^2-b)| ≤ 4/100000 := by
  have habs : |(|s|)-a| ≤ 1/100000 := by
    simpa [abs_of_nonneg ha0] using (abs_abs_sub_abs_le_abs_sub s a).trans hs
  have hs' := abs_le.mp habs
  have hsum : |(1998/1000:ℝ)-|s|-a| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith [abs_nonneg s]⟩
  have h1 : |(999/1000-|s|)^2-(999/1000-a)^2| ≤ 3/100000 := by
    have he : (999/1000-|s|)^2-(999/1000-a)^2 =
        (a-|s|)*(1998/1000-|s|-a) := by ring
    rw [he, abs_mul, abs_sub_comm a]
    exact (mul_le_mul habs hsum (abs_nonneg _) (by norm_num)).trans (by norm_num)
  calc
    _ = |((999/1000-|s|)^2-(999/1000-a)^2)-(q-b)| := by congr 1; ring
    _ ≤ |(999/1000-|s|)^2-(999/1000-a)^2|+|q-b| := abs_sub _ _
    _ ≤ _ := by linarith

theorem sym_good_inside {a b s q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/5)
    (hs : |s-a| ≤ 1/100000) (hq : |q-b| ≤ 1/100000)
    (hg : 1/10000 < (999/1000-a)^2-b) :
    0 < 999/1000-|s| ∧ q < (999/1000-|s|)^2 := by
  have habs : |(|s|)-a| ≤ 1/100000 := by
    simpa [abs_of_nonneg ha0] using (abs_abs_sub_abs_le_abs_sub s a).trans hs
  have hs' := (abs_le.mp habs).2
  have he := (abs_le.mp (sym_gap_error ha0 ha1 hs hq)).1
  exact ⟨by linarith, by linarith⟩

theorem sym_good_outside {a b s q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/5)
    (hs : |s-a| ≤ 1/100000) (hq : |q-b| ≤ 1/100000)
    (hg : (999/1000-a)^2-b < -1/10000) :
    (999/1000-|s|)^2 < q := by
  have he := (abs_le.mp (sym_gap_error ha0 ha1 hs hq)).2
  linarith

end OrnsteinUhlenbeckTorsion
