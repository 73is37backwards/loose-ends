module
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open MeasureTheory Set Module
open scoped ENNReal Pointwise
namespace HardyLatticeSampling
noncomputable section

/-- A nonnegative sampling weight with integral exceeding the threshold times
the fundamental-cell measure has a lattice translate whose total sample
weight exceeds the threshold. No Riemann-sum limit is required. -/
theorem strict_fundamental_sample {G X : Type*} [AddGroup G] [AddAction G X]
    [MeasurableSpace X] {μ : Measure X}
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] [Countable G]
    {s : Set X} (hFD : IsAddFundamentalDomain G s μ)
    (f : X → ℝ≥0∞) (hf : Measurable f) (C : ℝ≥0∞)
    (hstrict : C * μ s < ∫⁻ x, f x ∂μ) :
    ∃ x ∈ s, C < ∑' g : G, f (g +ᵥ x) := by
  by_contra! h
  have heq : ∫⁻ x, f x ∂μ = ∫⁻ x in s, ∑' g : G, f (g +ᵥ x) ∂μ := by
    rw [hFD.lintegral_eq_tsum'' f]
    exact (lintegral_tsum (fun g => (hf.comp (measurable_const_vadd g)).aemeasurable)).symm
  have hle : (∫⁻ x in s, ∑' g : G, f (g +ᵥ x) ∂μ) ≤ C * μ s := by
    calc
      _ ≤ ∫⁻ _ in s, C ∂μ := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff'₀ hFD.nullMeasurableSet]
        exact ae_of_all _ h
      _ = _ := setLIntegral_const _ _
  exact (not_le_of_gt hstrict) (by rwa [← heq] at hle)

/-- The scaled coordinate lattice in dimension two. -/
def scaledBasis (a : ℝ) (ha : 0 < a) : Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).isUnitSMul fun _ => isUnit_iff_ne_zero.mpr ha.ne'

theorem scaledBasis_volume (a : ℝ) (ha : 0 < a) :
    volume (ZSpan.fundamentalDomain (scaledBasis a ha)) = ENNReal.ofReal (a^2) := by
  rw [ZSpan.measure_fundamentalDomain _ volume (Pi.basisFun ℝ (Fin 2))]
  unfold scaledBasis
  rw [Basis.det_isUnitSMul]
  simp [pow_two, ZSpan.fundamentalDomain_pi_basisFun,
    volume_pi, Measure.pi_pi, Real.volume_Ico]

theorem scaled_lattice_sample (a : ℝ) (ha : 0 < a)
    (f : (Fin 2 → ℝ) → ℝ≥0∞) (hf : Measurable f) (C : ℝ≥0∞)
    (hstrict : C * ENNReal.ofReal (a^2) < ∫⁻ x, f x) :
    ∃ x ∈ ZSpan.fundamentalDomain (scaledBasis a ha),
      C < ∑' g : (Submodule.span ℤ (Set.range (scaledBasis a ha))).toAddSubgroup, f (g +ᵥ x) := by
  let _ : Countable (Submodule.span ℤ (Set.range (scaledBasis a ha))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (scaledBasis a ha)))
    infer_instance
  apply strict_fundamental_sample
    (ZSpan.isAddFundamentalDomain' (scaledBasis a ha) volume) f hf C
  rw [scaledBasis_volume]
  exact hstrict

theorem scaled_lattice_finite_sample (a : ℝ) (ha : 0 < a)
    (f : (Fin 2 → ℝ) → ℝ≥0∞) (hf : Measurable f) (C : ℝ≥0∞)
    (hstrict : C * ENNReal.ofReal (a^2) < ∫⁻ x, f x) :
    ∃ x ∈ ZSpan.fundamentalDomain (scaledBasis a ha),
      ∃ s : Finset ((Submodule.span ℤ (Set.range (scaledBasis a ha))).toAddSubgroup),
      C < ∑ g ∈ s, f (g +ᵥ x) := by
  obtain ⟨x,hx,h⟩ := scaled_lattice_sample a ha f hf C hstrict
  rw [tsum_eq_iSup_sum] at h
  exact ⟨x,hx,lt_iSup_iff.mp h⟩

#print axioms scaled_lattice_finite_sample
#print axioms strict_fundamental_sample
#print axioms scaledBasis_volume
#print axioms scaled_lattice_sample
end
end HardyLatticeSampling

end AvkhadievHardyProblem8
