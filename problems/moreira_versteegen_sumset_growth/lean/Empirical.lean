module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseGeneric
public import problems.moreira_versteegen_sumset_growth.lean.RichSelection
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Dynamics.Ergodic.Function

@[expose] public section

namespace MoreiraVersteegenGrowth
noncomputable section
open Finset Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal BigOperators BoundedContinuousFunction symmDiff

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]

/-- Probability measure giving equal weight to all orbit times in a nonempty finite set. -/
def finiteEmpirical (T : ℤ → X → X) (w : X) (F : Finset ℤ) (hF : F.Nonempty) :
    ProbabilityMeasure X := by
  classical
  refine ⟨((F.card : ℝ≥0∞)⁻¹) • (∑ t ∈ F, Measure.dirac (T t w)), ⟨?_⟩⟩
  simp [smul_apply, ENNReal.inv_mul_cancel, hF.card_ne_zero]

omit [CompactSpace X] in
/-- Its integrals are exactly the finite orbit averages. -/
theorem integral_finiteEmpirical (T : ℤ → X → X) (w : X) (F : Finset ℤ)
    (hF : F.Nonempty) (f : X →ᵇ ℝ) :
    (∫ x, f x ∂(finiteEmpirical T w F hF : Measure X)) =
      prefixAverage F (fun t => f (T t w)) := by
  classical
  change (∫ x, f x ∂((F.card : ℝ≥0∞)⁻¹) • (∑ t ∈ F, Measure.dirac (T t w))) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, prefixAverage, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  · intro t _
    exact f.integrable (μ := Measure.dirac (T t w))

/-- The finite averaging error under translation is bounded by the symmetric difference. -/
theorem prefixAverage_shift_bound (F : Finset ℤ) (hF : F.Nonempty) (t : ℤ)
    (v : ℤ → ℝ) (C : ℝ) (hv : ∀ a, |v a| ≤ C) :
    |prefixAverage F (fun a => v (a+t)) - prefixAverage F v| ≤
      C * ((F ∆ shiftImage F t).card : ℝ) / (F.card : ℝ) := by
  classical
  let G := shiftImage F t
  have hsum : ∑ a ∈ F, v (a+t) = ∑ a ∈ G, v a := by
    change _ = ∑ a ∈ shiftImage F t, v a
    rw [shiftImage, Finset.sum_image]
    intro a _ b _ hab
    exact add_right_cancel hab
  rw [prefixAverage, prefixAverage, hsum, ← sub_div, abs_div]
  have hpos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  rw [abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  have h1 := Finset.sum_inter_add_sum_sdiff G F v
  have h2 := Finset.sum_inter_add_sum_sdiff F G v
  rw [Finset.inter_comm F G] at h2
  have he : (∑ a ∈ G, v a) - (∑ a ∈ F, v a) =
      (∑ a ∈ G \ F, v a) - (∑ a ∈ F \ G, v a) := by linarith
  rw [he]
  have hbound (S : Finset ℤ) : |∑ a ∈ S, v a| ≤ C * S.card := by
    calc
      _ ≤ ∑ a ∈ S, |v a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ S, C := Finset.sum_le_sum (fun a _ => hv a)
      _ = _ := by simp [mul_comm]
  have hcard : (F ∆ G).card = (F \ G).card + (G \ F).card := by
    rw [Finset.symmDiff_def, card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hxy hyx
    exact (mem_sdiff.mp hxy).2 (mem_sdiff.mp hyx).1
  calc
    |(∑ a ∈ G \ F, v a) - (∑ a ∈ F \ G, v a)| ≤
        |∑ a ∈ G \ F, v a| + |∑ a ∈ F \ G, v a| := abs_sub _ _
    _ ≤ C * (G \ F).card + C * (F \ G).card := add_le_add (hbound _) (hbound _)
    _ = _ := by
      change C * (G \ F).card + C * (F \ G).card = C * ((F ∆ G).card : ℝ)
      rw [hcard, Nat.cast_add]
      ring

omit [CompactSpace X] [SecondCountableTopology X] in
/-- A weakly generic orbit along a rich Følner sequence is invariant under the action. -/
theorem generic_measurePreserving {h F M} (T : ℤ → X → X) (w : X)
    (hcont : ∀ t, Continuous (T t)) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (hr : RichSequence h F M) (μ : ProbabilityMeasure X)
    (hg : Generic T w F (μ : Measure X)) :
    MeasurePreserving (T 1) (μ : Measure X) (μ : Measure X) := by
  refine ⟨(hcont 1).measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (hcont 1).aemeasurable f.continuous.aestronglyMeasurable]
  have hA := hg (f.compContinuous ⟨T 1, hcont 1⟩)
  have hB := hg f
  have hlim := hA.sub hB
  have hdiff : Tendsto (fun n => |prefixAverage (F n) (fun t => f (T 1 (T t w))) -
      prefixAverage (F n) (fun t => f (T t w))|) atTop (𝓝 0) := by
    have hlim' := (hr.folner_symmDiff 1).const_mul ‖f‖
    simp at hlim'
    apply squeeze_zero (fun n => abs_nonneg _) _ hlim'
    intro n
    have he : (fun t => f (T 1 (T t w))) = fun t => f (T (t+1) w) := by
      funext t
      rw [add_comm t 1, hadd]
    rw [he]
    simpa [mul_div_assoc] using prefixAverage_shift_bound (F n) (hr.nonempty n) 1
      (fun t => f (T t w)) ‖f‖ (fun t => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (T t w))
  have hlimabs := hlim.abs
  have hlimabs' : Tendsto (fun n => |prefixAverage (F n) (fun t => f (T 1 (T t w))) -
      prefixAverage (F n) (fun t => f (T t w))|) atTop
      (𝓝 |(∫ x, f (T 1 x) ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)|) := by
    simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using hlimabs
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hlimabs' hdiff))

/-- Extract an invariant weak empirical limit along an actual subsequence of the given
rich Følner sets. Compactness and weak convergence are provided by Mathlib. -/
theorem rich_generic_limit {h F M}
    (T : ℤ → X → X) (w : X) (hcont : ∀ t, Continuous (T t))
    (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (hr : RichSequence h F M) :
    ∃ μ : ProbabilityMeasure X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Generic T w (F ∘ σ) (μ : Measure X) ∧
      MeasurePreserving (T 1) (μ : Measure X) (μ : Measure X) := by
  let u : ℕ → ProbabilityMeasure X := fun n => finiteEmpirical T w (F n) (hr.nonempty n)
  obtain ⟨μ, σ, hσ, hlim⟩ := SeqCompactSpace.tendsto_subseq u
  have hg : Generic T w (F ∘ σ) (μ : Measure X) := by
    intro f
    have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
    simpa only [u, Function.comp_apply, integral_finiteEmpirical] using hh
  exact ⟨μ, σ, hσ, hg, generic_measurePreserving T w hcont hadd (hr.comp hσ) μ hg⟩

end
end MoreiraVersteegenGrowth
