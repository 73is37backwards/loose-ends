module
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathNorm

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace HardyGlobalPathComplete
noncomputable section
open Classical HardyGlobalAssembly HardyGlobalPathNorm
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Weighted sequence p-norm as an extended nonnegative real. -/
def weightedNorm {I : Type*} (w : I → ℝ≥0∞) (V : I → ℝ) (p : ℝ) : ℝ≥0∞ :=
  (∑' i, w i*(ENNReal.ofReal |V i|)^p)^(1/p)

/-- Sampling from a weighted sequence into measurable first-hit cells. -/
theorem sampling_norm (B : ℕ → Set X) (V : ℕ → ℝ) (hB : ∀ i, MeasurableSet (B i))
    (p : ℝ) (hp : 0 < p) (w : ℕ → ℝ≥0∞) (K : ℝ≥0∞)
    (hvol : ∀ i, μ (cell B i) ≤ K*w i) :
    eLpNorm (cellSample B V) (ENNReal.ofReal p) (μ.restrict (⋃ i, B i)) ≤
      K^(1/p)*weightedNorm w V p := by
  rw [eLpNorm_real_eq _ (cellSample_measurable B V hB) p hp]
  exact power_to_norm _ _ _ p hp (cellSample_bound B V hB p w K hvol)

/-- Continuous norm bound directly from the actual real path estimate. -/
theorem cell_error_from_real_path (B C : ℕ → Set X) (hB : ∀ i, MeasurableSet (B i))
    (hC : ∀ i, MeasurableSet (C i)) (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfint : ∀ i, IntegrableOn f (C i) μ) (v : X → ℝ) (hv : Measurable v) (V : ℕ → ℝ)
    (p : ℝ) (hp : 0 < p) (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (K M : ℝ≥0∞) (D J : ℝ) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hvol : ∀ i, μ (cell B i) ≤ K*ENNReal.ofReal (s i))
    (hoverlap : ∀ x, (∑' i, (C i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ M)
    (hpath : ∀ i x, x ∈ cell B i →
      |v x-V i| ≤ D*((J/s i)*∫ y in C i, f y ∂μ)^(1/p)) :
    eLpNorm (fun x => v x-cellSample B V x) (ENNReal.ofReal p) (μ.restrict (⋃ i, B i)) ≤
      (K*((ENNReal.ofReal D)^p*ENNReal.ofReal J)*M)^(1/p)*(∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) := by
  apply cell_error_norm B C hB hC (fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal v hv V p hp
    (fun i => ENNReal.ofReal (s i)) K _ M
  · intro i
    exact ⟨by simpa using hs i, ENNReal.ofReal_ne_top⟩
  · exact hvol
  · exact hoverlap
  · intro i x hx
    exact path_power (C i) f hf0 (hfint i) (v x-V i) D J (s i) p hD hJ (hs i) hp (hpath i x hx)

/-- Discrete norm of the mean-edge defect directly from real path estimates. -/
theorem weighted_defect_from_real_path [Countable I] (C : I → Set X)
    (hC : ∀ i, MeasurableSet (C i)) (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfint : ∀ i, IntegrableOn f (C i) μ) {J : Type*} (t : Finset J)
    (π L : J → ℝ) (V PV : I → ℝ) (childValue : I → J → ℝ)
    (p : ℝ) (hp : 0 < p) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (M : ℝ≥0∞)
    (hπ : ∀ j ∈ t, 0 ≤ π j) (hL : ∀ j ∈ t, 0 ≤ L j) (hπsum : ∑ j ∈ t, π j = 1)
    (hPV : ∀ i, PV i = ∑ j ∈ t, π j*childValue i j)
    (hoverlap : ∀ x, (∑' i, (C i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ M)
    (hpath : ∀ i j, j ∈ t →
      |V i-childValue i j| ≤ A*L j*((K/s i)*∫ y in C i, f y ∂μ)^(1/p)) :
    weightedNorm (fun i => ENNReal.ofReal (s i)) (fun i => V i-PV i) p ≤
      (((ENNReal.ofReal (A*(∑ j ∈ t, π j*L j)))^p*ENNReal.ofReal K)*M)^(1/p)*
        (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) := by
  unfold weightedNorm
  apply power_to_norm _ _ _ p hp
  apply weighted_defect_bound C hC (fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal
    (fun i => V i-PV i) p (fun i => ENNReal.ofReal (s i)) _ M
  · intro i
    exact ⟨by simpa using hs i, ENNReal.ofReal_ne_top⟩
  · exact hoverlap
  · intro i
    apply path_power (C i) f hf0 (hfint i) (V i-PV i) (A*(∑ j ∈ t, π j*L j)) K (s i) p
      (mul_nonneg hA (Finset.sum_nonneg (fun j hj => mul_nonneg (hπ j hj) (hL j hj)))) hK (hs i) hp
    rw [hPV i]
    exact row_path_bound t π L (childValue i) (V i) A
      (((K/s i)*∫ y in C i, f y ∂μ)^(1/p)) hπ hπsum (fun j hj => hpath i j hj)

#print axioms sampling_norm
#print axioms cell_error_from_real_path
#print axioms weighted_defect_from_real_path
end
end HardyGlobalPathComplete

end AvkhadievHardyProblem8
