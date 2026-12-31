module
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open MeasureTheory ProbabilityTheory Finset

/-- The four elementary moments of a centered scalar Gaussian of variance `s`.
The Gaussian integration facts and existence of the driving Brownian motion are
classical inputs; all radial-square moment arithmetic below is derived. -/
structure CenteredGaussianMoments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ℝ) (s : ℝ) : Prop where
  measurable : Measurable Z
  int1 : Integrable Z μ
  int2 : Integrable (fun ω => Z ω ^ 2) μ
  int3 : Integrable (fun ω => Z ω ^ 3) μ
  int4 : Integrable (fun ω => Z ω ^ 4) μ
  mean : (∫ ω, Z ω ∂μ) = 0
  second : (∫ ω, Z ω ^ 2 ∂μ) = s
  third : (∫ ω, Z ω ^ 3 ∂μ) = 0
  fourth : (∫ ω, Z ω ^ 4 ∂μ) = 3*s^2

/-- The centered square of a Gaussian with a deterministic shift. -/
def shiftedSquare (m s z : ℝ) : ℝ := (m+z)^2-m^2-s

theorem shiftedSquare_eq (m s z : ℝ) : shiftedSquare m s z = z^2 + 2*m*z-s := by
  unfold shiftedSquare
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : Ω → ℝ} {s : ℝ}

theorem shiftedSquare_integrable (h : CenteredGaussianMoments μ Z s) (m : ℝ) :
    Integrable (fun ω => shiftedSquare m s (Z ω)) μ := by
  simp_rw [shiftedSquare_eq]
  exact (h.int2.add (h.int1.const_mul (2*m))).sub (integrable_const s)

theorem shiftedSquare_mean (h : CenteredGaussianMoments μ Z s) (m : ℝ) :
    (∫ ω, shiftedSquare m s (Z ω) ∂μ) = 0 := by
  simp_rw [shiftedSquare_eq]
  rw [integral_sub (f := fun ω => Z ω^2+2*m*Z ω) (g := fun _ => s)
      (h.int2.add (h.int1.const_mul (2*m))) (integrable_const s),
    integral_add (f := fun ω => Z ω^2) (g := fun ω => 2*m*Z ω)
      h.int2 (h.int1.const_mul (2*m)), integral_const_mul,
    h.mean, h.second]
  simp

theorem shiftedSquare_sq_expansion (m s z : ℝ) :
    shiftedSquare m s z ^ 2 = z^4+4*m*z^3+(4*m^2-2*s)*z^2-4*m*s*z+s^2 := by
  unfold shiftedSquare
  ring

theorem shiftedSquare_sq_integrable (h : CenteredGaussianMoments μ Z s) (m : ℝ) :
    Integrable (fun ω => shiftedSquare m s (Z ω)^2) μ := by
  simp_rw [shiftedSquare_sq_expansion]
  exact (((h.int4.add (h.int3.const_mul (4*m))).add
    (h.int2.const_mul (4*m^2-2*s))).sub (h.int1.const_mul (4*m*s))).add
    (integrable_const (s^2))

theorem shiftedSquare_second (h : CenteredGaussianMoments μ Z s) (m : ℝ) :
    (∫ ω, shiftedSquare m s (Z ω)^2 ∂μ) = 2*s^2+4*m^2*s := by
  simp_rw [shiftedSquare_sq_expansion]
  rw [integral_add (f := fun ω => Z ω^4+4*m*Z ω^3+(4*m^2-2*s)*Z ω^2-4*m*s*Z ω)
      (g := fun _ => s^2) (((h.int4.add (h.int3.const_mul (4*m))).add
    (h.int2.const_mul (4*m^2-2*s))).sub (h.int1.const_mul (4*m*s)))
      (integrable_const (s^2)),
    integral_sub (f := fun ω => Z ω^4+4*m*Z ω^3+(4*m^2-2*s)*Z ω^2)
      (g := fun ω => 4*m*s*Z ω) ((h.int4.add (h.int3.const_mul (4*m))).add
      (h.int2.const_mul (4*m^2-2*s))) (h.int1.const_mul (4*m*s)),
    integral_add (f := fun ω => Z ω^4+4*m*Z ω^3) (g := fun ω => (4*m^2-2*s)*Z ω^2)
      (h.int4.add (h.int3.const_mul (4*m))) (h.int2.const_mul (4*m^2-2*s)),
    integral_add (f := fun ω => Z ω^4) (g := fun ω => 4*m*Z ω^3) h.int4 (h.int3.const_mul (4*m)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    h.mean, h.second, h.third, h.fourth]
  simp; ring

omit [IsProbabilityMeasure μ] in
/-- Summing uncorrelated square-integrable variables adds their second moments. -/
theorem integral_sq_sum_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Ω → ℝ)
    (hprod : ∀ i j, Integrable (fun ω => f i ω * f j ω) μ)
    (horth : ∀ i j, i ≠ j → (∫ ω, f i ω * f j ω ∂μ) = 0) :
    (∫ ω, (∑ i, f i ω)^2 ∂μ) = ∑ i, (∫ ω, f i ω ^ 2 ∂μ) := by
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum Finset.univ (f := fun i ω => ∑ j, f i ω * f j ω)
      (fun i _ => integrable_finsetSum Finset.univ (f := fun j ω => f i ω * f j ω)
        (fun j _ => hprod i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum Finset.univ (f := fun j ω => f i ω * f j ω) (fun j _ => hprod i j)]
  exact Finset.sum_eq_single i (fun j hj hji => horth i j hji.symm) (by simp)

/-- Exact transverse quadratic moment, derived from scalar Gaussian moments
and independence rather than postulating a radial-square formula. -/
theorem gaussian_radial_second {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (Z : ι → Ω → ℝ) (s : ℝ)
    (h : ∀ i, CenteredGaussianMoments μ (Z i) s)
    (hi : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ) :
    (∫ ω, (∑ i, shiftedSquare (m i) s (Z i ω))^2 ∂μ) =
      2*(Fintype.card ι : ℝ)*s^2 + 4*(∑ i, m i ^ 2)*s := by
  let f (i : ι) (ω : Ω) := shiftedSquare (m i) s (Z i ω)
  have hf : ∀ i, Integrable (f i) μ := fun i => shiftedSquare_integrable (h i) _
  have hind : ∀ i j, i ≠ j → IndepFun (f i) (f j) μ := by
    intro i j hij
    exact (hi i j hij).comp (φ := shiftedSquare (m i) s) (ψ := shiftedSquare (m j) s)
      (by unfold shiftedSquare; fun_prop) (by unfold shiftedSquare; fun_prop)
  have hp : ∀ i j, Integrable (fun ω => f i ω * f j ω) μ := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [← pow_two] using shiftedSquare_sq_integrable (h i) (m i)
    · exact (hind i j hij).integrable_mul (hf i) (hf j)
  have ho : ∀ i j, i ≠ j → (∫ ω, f i ω * f j ω ∂μ) = 0 := by
    intro i j hij
    rw [(hind i j hij).integral_fun_mul_eq_mul_integral (hf i).1 (hf j).1]
    change (∫ ω, shiftedSquare (m i) s (Z i ω) ∂μ) *
      (∫ ω, shiftedSquare (m j) s (Z j ω) ∂μ) = 0
    rw [shiftedSquare_mean (h i), shiftedSquare_mean (h j), zero_mul]
  calc
    _ = ∑ i, (∫ ω, f i ω ^ 2 ∂μ) := integral_sq_sum_of_orthogonal f hp ho
    _ = ∑ i : ι, (2*s^2+4*m i ^ 2*s) := by
      apply Finset.sum_congr rfl
      intro i _
      exact shiftedSquare_second (h i) _
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_mul]
      ring

/-- The finite radial-square fluctuation has an integrable square. -/
theorem gaussian_radial_sum_sq_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (Z : ι → Ω → ℝ) (s : ℝ)
    (h : ∀ i, CenteredGaussianMoments μ (Z i) s)
    (hi : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ) :
    Integrable (fun ω => (∑ i, shiftedSquare (m i) s (Z i ω))^2) μ := by
  let f (i : ι) (ω : Ω) := shiftedSquare (m i) s (Z i ω)
  have hf : ∀ i, Integrable (f i) μ := fun i => shiftedSquare_integrable (h i) _
  have hind : ∀ i j, i ≠ j → IndepFun (f i) (f j) μ := by
    intro i j hij
    exact (hi i j hij).comp (φ := shiftedSquare (m i) s) (ψ := shiftedSquare (m j) s)
      (by unfold shiftedSquare; fun_prop) (by unfold shiftedSquare; fun_prop)
  have hp : ∀ i j, Integrable (fun ω => f i ω * f j ω) μ := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [← pow_two] using shiftedSquare_sq_integrable (h i) (m i)
    · exact (hind i j hij).integrable_mul (hf i) (hf j)
  change Integrable (fun ω => (∑ i, f i ω)^2) μ
  simp_rw [pow_two, Finset.sum_mul_sum]
  exact integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
      (fun j _ => hp i j))

/-- Scaled radial moment for dimension `d+1` and initial squared radius `q`. -/
theorem gaussian_radial_scaled_second (d : ℕ) (m : Fin (d+1) → ℝ)
    (Z : Fin (d+1) → Ω → ℝ) (s q : ℝ)
    (h : ∀ i, CenteredGaussianMoments μ (Z i) s)
    (hi : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ)
    (hm : ∑ i, m i ^ 2 = ((d:ℝ)+1)*q) :
    (∫ ω, ((∑ i, shiftedSquare (m i) s (Z i ω)) / ((d:ℝ)+1))^2 ∂μ) =
      (2*s^2+4*q*s)/((d:ℝ)+1) := by
  simp_rw [div_pow, div_eq_mul_inv]
  rw [integral_mul_const, gaussian_radial_second m Z s h hi, hm]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  field_simp

theorem gaussian_radial_scaled_integrable (d : ℕ) (m : Fin (d+1) → ℝ)
    (Z : Fin (d+1) → Ω → ℝ) (s : ℝ)
    (h : ∀ i, CenteredGaussianMoments μ (Z i) s)
    (hi : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ) :
    Integrable (fun ω => ((∑ i, shiftedSquare (m i) s (Z i ω)) / ((d:ℝ)+1))^2) μ := by
  simp_rw [div_pow, div_eq_mul_inv]
  exact (gaussian_radial_sum_sq_integrable m Z s h hi).mul_const _

omit [IsProbabilityMeasure μ] in
/-- Scaled axial moment. -/
theorem gaussian_axial_scaled_second (h : CenteredGaussianMoments μ Z s) (d : ℕ) :
    (∫ ω, (Z ω / Real.sqrt ((d:ℝ)+1))^2 ∂μ) = s/((d:ℝ)+1) := by
  simp_rw [div_pow, div_eq_mul_inv]
  rw [integral_mul_const, h.second, Real.sq_sqrt (by positivity)]

omit [IsProbabilityMeasure μ] in
theorem gaussian_axial_scaled_integrable (h : CenteredGaussianMoments μ Z s) (d : ℕ) :
    Integrable (fun ω => (Z ω / Real.sqrt ((d:ℝ)+1))^2) μ := by
  simp_rw [div_pow, div_eq_mul_inv]
  exact h.int2.mul_const _

end OrnsteinUhlenbeckTorsion
