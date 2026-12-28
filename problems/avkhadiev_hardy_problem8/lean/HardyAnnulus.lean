module
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric ENNReal
open scoped ENNReal

namespace HardyAnnulus
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def annulus {n : ℕ} (x : E n) (a b : ℝ) : Set (E n) :=
  {y | a ≤ dist x y ∧ dist x y ≤ b}

def mass {n : ℕ} (x : E n) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in annulus x a b, ENNReal.ofReal (((dist x y)^n)⁻¹)

def shellBound (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.exp 1)^n) * volume (closedBall (0 : E n) 1)

theorem shell_mass {n : ℕ} (x : E n) (a : ℝ) (ha : 0 < a) :
    mass x a (a * Real.exp 1) ≤ shellBound n := by
  have hsub : annulus x a (a * Real.exp 1) ⊆ closedBall x (a * Real.exp 1) := by
    intro y hy
    rw [mem_closedBall, dist_comm]
    exact hy.2
  unfold mass shellBound
  calc
    (∫⁻ y in annulus x a (a * Real.exp 1), ENNReal.ofReal (((dist x y)^n)⁻¹)) ≤
        ∫⁻ _ in annulus x a (a * Real.exp 1), ENNReal.ofReal ((a^n)⁻¹) := by
      apply setLIntegral_mono measurable_const
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      have hypos : 0 < dist x y := ha.trans_le hy.1
      exact (inv_le_inv₀ (pow_pos hypos _) (pow_pos ha _)).2
        (pow_le_pow_left₀ ha.le hy.1 _)
    _ = ENNReal.ofReal ((a^n)⁻¹) * volume (annulus x a (a * Real.exp 1)) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ((a^n)⁻¹) * volume (closedBall x (a * Real.exp 1)) := by gcongr
    _ = ENNReal.ofReal ((Real.exp 1)^n) * volume (closedBall (0 : E n) 1) := by
      rw [Measure.addHaar_closedBall' (volume : Measure (E n)) x (by positivity),
        finrank_euclideanSpace, Fintype.card_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

theorem mass_mono_right {n : ℕ} (x : E n) (a b c : ℝ) (h : b ≤ c) :
    mass x a b ≤ mass x a c := by
  unfold mass
  apply lintegral_mono_set
  intro y hy
  exact ⟨hy.1, hy.2.trans h⟩

theorem mass_split {n : ℕ} (x : E n) (a b c : ℝ) :
    mass x a c ≤ mass x a b + mass x b c := by
  unfold mass
  calc
    _ ≤ ∫⁻ y in annulus x a b ∪ annulus x b c, ENNReal.ofReal (((dist x y)^n)⁻¹) := by
      apply lintegral_mono_set
      intro y hy
      by_cases h : dist x y ≤ b
      · exact Or.inl ⟨hy.1,h⟩
      · exact Or.inr ⟨le_of_not_ge h,hy.2⟩
    _ ≤ _ := lintegral_union_le _ _ _

theorem mass_exp_steps {n : ℕ} (x : E n) (a : ℝ) (ha : 0 < a) (m : ℕ) :
    mass x a (a * Real.exp (m : ℝ)) ≤ (↑m + 1) * shellBound n := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, Real.exp_zero, mul_one, zero_add, one_mul]
    exact (mass_mono_right x a a (a*Real.exp 1) (by nlinarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)])).trans (shell_mass x a ha)
  | succ m ih =>
    have hb : 0 < a * Real.exp (m : ℝ) := mul_pos ha (Real.exp_pos _)
    have hstep : a * Real.exp ((m+1 : ℕ) : ℝ) = (a * Real.exp (m : ℝ)) * Real.exp 1 := by
      rw [Nat.cast_add, Nat.cast_one, Real.exp_add, mul_assoc]
    rw [hstep]
    calc
      _ ≤ mass x a (a * Real.exp (m : ℝ)) +
          mass x (a * Real.exp (m : ℝ)) ((a * Real.exp (m : ℝ)) * Real.exp 1) := mass_split _ _ _ _
      _ ≤ (↑m+1)*shellBound n + shellBound n := add_le_add ih (shell_mass x _ hb)
      _ = (↑(m+1 : ℕ)+1)*shellBound n := by simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem annulus_lintegral_bound {n : ℕ} (x : E n) (L : ℕ) (hL : 1 ≤ L) :
    mass x (Real.exp (-2*(L:ℝ))) (Real.exp (2*(L:ℝ))) ≤ (5*(L:ℝ≥0∞)) * shellBound n := by
  have heq : Real.exp (2*(L:ℝ)) = Real.exp (-2*(L:ℝ)) * Real.exp ((4*L : ℕ) : ℝ) := by
    rw [← Real.exp_add, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  rw [heq]
  refine (mass_exp_steps x _ (Real.exp_pos _) (4*L)).trans ?_
  gcongr
  rw [Nat.cast_mul, Nat.cast_ofNat, show (5:ℝ≥0∞)=4+1 by norm_num, add_mul, one_mul]
  exact add_le_add le_rfl (by exact_mod_cast hL)

theorem shellBound_ne_top (n : ℕ) : shellBound n ≠ ⊤ := by
  unfold shellBound
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne

theorem measurable_radial {n : ℕ} (x : E n) :
    Measurable (fun y : E n => ((dist x y)^n)⁻¹) := by fun_prop

theorem annulus_integrable {n : ℕ} (x : E n) (L : ℕ) (hL : 1 ≤ L) :
    IntegrableOn (fun y => ((dist x y)^n)⁻¹) (annulus x (Real.exp (-2*(L:ℝ))) (Real.exp (2*(L:ℝ)))) := by
  refine ⟨(measurable_radial x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg dist_nonneg _))]
  have hfinite : (5*(L:ℝ≥0∞))*shellBound n < ⊤ := by
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top L)) (shellBound_ne_top n))
  exact (annulus_lintegral_bound x L hL).trans_lt hfinite

theorem annulus_integral_bound {n : ℕ} (x : E n) (L : ℕ) (hL : 1 ≤ L) :
    (∫ y in annulus x (Real.exp (-2*(L:ℝ))) (Real.exp (2*(L:ℝ))), ((dist x y)^n)⁻¹)
      ≤ (5 * (Real.exp 1)^n * (volume (closedBall (0 : E n) 1)).toReal) * (L:ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => by positivity))
    (measurable_radial x).aestronglyMeasurable]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top L)) (shellBound_ne_top n))
    (annulus_lintegral_bound x L hL)
  unfold shellBound at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ (Real.exp 1)^n by positivity)] at h
  change (mass x (Real.exp (-2*(L:ℝ))) (Real.exp (2*(L:ℝ)))).toReal ≤ _
  calc
    _ ≤ 5 * (L:ℝ) * ((Real.exp 1)^n * (volume (closedBall (0 : E n) 1)).toReal) := h
    _ = _ := by ring

theorem annulus_integral_rpow_bound {n : ℕ} (x : E n) (L : ℕ) (hL : 1 ≤ L) :
    (∫ y in annulus x (Real.exp (-2*(L:ℝ))) (Real.exp (2*(L:ℝ))), (dist x y) ^ (-(n:ℝ)))
      ≤ (5 * (Real.exp 1)^n * (volume (closedBall (0 : E n) 1)).toReal) * (L:ℝ) := by
  simp_rw [Real.rpow_neg dist_nonneg, Real.rpow_natCast]
  exact annulus_integral_bound x L hL

#print axioms annulus_integrable
#print axioms annulus_integral_bound
#print axioms annulus_integral_rpow_bound
#print axioms shell_mass
#print axioms annulus_lintegral_bound
end
end HardyAnnulus

end AvkhadievHardyProblem8
