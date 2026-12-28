module
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalAssembly
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace HardyGlobalPathNorm
noncomputable section
open Classical
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Raise the actual moving-path estimate to the p-th power and convert
the nonnegative Bochner integral to a Lebesgue integral. -/
theorem path_power (C : Set X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn f C μ) (d D K s p : ℝ)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hs : 0 < s) (hp : 0 < p)
    (hpath : |d| ≤ D*((K/s)*∫ x in C, f x ∂μ)^(1/p)) :
    (ENNReal.ofReal |d|)^p ≤ ((ENNReal.ofReal D)^p * ENNReal.ofReal K)/ENNReal.ofReal s *
      ∫⁻ x in C, ENNReal.ofReal (f x) ∂μ := by
  have hint : 0 ≤ ∫ x in C,f x ∂μ := integral_nonneg hf
  have hbase : 0 ≤ K/s*(∫ x in C,f x ∂μ) := mul_nonneg (div_nonneg hK hs.le) hint
  have hh := Real.rpow_le_rpow (abs_nonneg d) hpath hp.le
  rw [Real.mul_rpow hD (Real.rpow_nonneg hbase _), ← Real.rpow_mul hbase,
      show 1/p*p=1 by field_simp, Real.rpow_one] at hh
  have h := ENNReal.ofReal_le_ofReal hh
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hD _),
      ← ENNReal.ofReal_rpow_of_nonneg hD hp.le,
      ENNReal.ofReal_mul (div_nonneg hK hs.le), ENNReal.ofReal_div_of_pos hs,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf)] at h
  rw [ENNReal.div_eq_inv_mul] at h ⊢
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

/-- Average the edge differences while keeping the mean edge length,
rather than replacing it by a maximum. -/
theorem row_path_bound {J : Type*} (t : Finset J) (π L U : J → ℝ)
    (v A Q : ℝ) (hπ : ∀ i ∈ t, 0 ≤ π i) (hsum : ∑ i ∈ t, π i = 1)
    (hedge : ∀ i ∈ t, |v-U i| ≤ A*L i*Q) :
    |v-∑ i ∈ t, π i*U i| ≤ A*(∑ i ∈ t, π i*L i)*Q := by
  have heq : v-∑ i ∈ t, π i*U i = ∑ i ∈ t, π i*(v-U i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [heq]
  calc
    _ ≤ ∑ i ∈ t, |π i*(v-U i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ t, π i*(A*L i*Q) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hπ i hi)]
      exact mul_le_mul_of_nonneg_left (hedge i hi) (hπ i hi)
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Global countable weighted defect bound, using exactly the overlap
of the larger path-control balls. -/
theorem weighted_defect_bound [Countable I] (C : I → Set X) (hC : ∀ i, MeasurableSet (C i))
    (f : X → ℝ≥0∞) (hf : Measurable f) (D : I → ℝ) (p : ℝ)
    (w : I → ℝ≥0∞) (J M : ℝ≥0∞) (hw : ∀ i, w i ≠ 0 ∧ w i ≠ ⊤)
    (hoverlap : ∀ x, (∑' i, (C i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ M)
    (hpath : ∀ i, (ENNReal.ofReal |D i|)^p ≤ J/w i * ∫⁻ y in C i, f y ∂μ) :
    (∑' i, w i*(ENNReal.ofReal |D i|)^p) ≤ J*M*∫⁻ x, f x ∂μ := by
  calc
    _ ≤ ∑' i, J*(∫⁻ y in C i, f y ∂μ) := by
      apply tsum_le_tsum
      intro i
      calc
        _ ≤ w i*(J/w i * ∫⁻ y in C i, f y ∂μ) := mul_le_mul_right (hpath i) _
        _ = _ := by
          rw [ENNReal.div_eq_inv_mul]
          calc
            _ = J*(w i * (w i)⁻¹)*(∫⁻ y in C i, f y ∂μ) := by ac_rfl
            _ = _ := by rw [ENNReal.mul_inv_cancel (hw i).1 (hw i).2, mul_one]
    _ = J*(∑' i, ∫⁻ y in C i, f y ∂μ) := ENNReal.tsum_mul_left
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_right (HardyGlobalAssembly.multiplicity_lintegral (μ := μ) C hC f hf M hoverlap) J

/-- Take the p-th root with no finite-sum or finiteness assumption. -/
theorem power_to_norm (a b C : ℝ≥0∞) (p : ℝ) (hp : 0 < p) (h : a ≤ C*b) :
    a^(1/p) ≤ C^(1/p)*b^(1/p) := by
  have hh := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1/p)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p)] at hh

/-- Exact actual Lp norm on the continuous weighted measure, not just
a p-th power integral. -/
theorem eLpNorm_real_eq (v : X → ℝ) (hv : Measurable v) (p : ℝ) (hp : 0 < p) :
    eLpNorm v (ENNReal.ofReal p) μ =
      (∫⁻ x, (ENNReal.ofReal |v x|)^p ∂μ)^(1/p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
  congr 1
  apply lintegral_congr
  intro x
  congr 1
  simp [← ofReal_norm,Real.norm_eq_abs]

theorem cell_error_norm (B C : ℕ → Set X) (hB : ∀ i, MeasurableSet (B i))
    (hC : ∀ i, MeasurableSet (C i)) (f : X → ℝ≥0∞) (hf : Measurable f) (v : X → ℝ) (hv : Measurable v)
    (V : ℕ → ℝ) (p : ℝ) (hp : 0 < p) (w : ℕ → ℝ≥0∞) (K J M : ℝ≥0∞)
    (hw : ∀ i, w i ≠ 0 ∧ w i ≠ ⊤) (hvol : ∀ i, μ (HardyGlobalAssembly.cell B i) ≤ K*w i)
    (hoverlap : ∀ x, (∑' i, (C i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ M)
    (hpath : ∀ i x, x ∈ HardyGlobalAssembly.cell B i →
      (ENNReal.ofReal |v x-V i|)^p ≤ J/w i * ∫⁻ y in C i, f y ∂μ) :
    eLpNorm (fun x => v x-HardyGlobalAssembly.cellSample B V x) (ENNReal.ofReal p) (μ.restrict (⋃ i, B i)) ≤
      (K*J*M)^(1/p)*(∫⁻ x, f x ∂μ)^(1/p) := by
  have hm : Measurable (fun x => v x-HardyGlobalAssembly.cellSample B V x) := hv.sub (HardyGlobalAssembly.cellSample_measurable B V hB)
  rw [eLpNorm_real_eq _ hm p hp]
  exact power_to_norm _ _ _ p hp (HardyGlobalAssembly.cell_error_bound B C hB hC f hf v V p w K J M hw hvol hoverlap hpath)

#print axioms path_power
#print axioms row_path_bound
#print axioms weighted_defect_bound
#print axioms power_to_norm
#print axioms eLpNorm_real_eq
#print axioms cell_error_norm
end
end HardyGlobalPathNorm

end AvkhadievHardyProblem8
