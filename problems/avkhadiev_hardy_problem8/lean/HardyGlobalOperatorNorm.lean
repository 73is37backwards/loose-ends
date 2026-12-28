module
public import problems.avkhadiev_hardy_problem8.lean.HardyWeightedOperator
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathComplete
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace HardyGlobalOperatorNorm
noncomputable section
open Classical HardyGlobalPathComplete HardyGlobalPathNorm HardyWeightedOperator

/-- Countable contraction in the exact extended weighted sequence norm,
using the finite weighted Hölder theorem on every finite parent family. -/
theorem weighted_operator_norm {W I : Type*} (t : Finset I) (child : W×I ↪ W)
    (w v : W → ℝ) (π : I → ℝ) (l p : ℝ) (hl : 0 < l) (hp : 1 < p)
    (hw : ∀ a, 0 ≤ w a) (hπ : ∀ i ∈ t, 0 ≤ π i)
    (hchild : ∀ a, ∀ i ∈ t, w (child (a,i))=l*w a) :
    weightedNorm (fun a => ENNReal.ofReal (w a)) (fun a => ∑ i ∈ t, π i*v (child (a,i))) p ≤
      ENNReal.ofReal ((massFactor t π p l)^(1/p)) * weightedNorm (fun a => ENNReal.ofReal (w a)) v p := by
  let B := massFactor t π p l
  have hB : 0 ≤ B := div_nonneg
    (Real.rpow_nonneg (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hπ i hi) _)) _) hl.le
  have hp0 : 0 < p := by linarith
  have heq (s : Finset W) (u : W → ℝ) :
      ENNReal.ofReal (∑ a ∈ s, w a*|u a|^p) =
        ∑ a ∈ s, ENNReal.ofReal (w a)*(ENNReal.ofReal |u a|)^p := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (hw a) (Real.rpow_nonneg (abs_nonneg _) _))]
    apply Finset.sum_congr rfl
    intro a _
    rw [ENNReal.ofReal_mul (hw a), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hpow : (∑' a, ENNReal.ofReal (w a)*(ENNReal.ofReal |∑ i ∈ t, π i*v (child (a,i))|)^p) ≤
      ENNReal.ofReal B*(∑' a, ENNReal.ofReal (w a)*(ENNReal.ofReal |v a|)^p) := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    let T := (s.product t).map child
    have hh := finite_weighted_operator s t T child w v π l p hl hp hw hπ
      (fun a _ i hi => hchild a i hi) (Finset.Subset.refl _)
    change (∑ a ∈ s,w a*|∑ i ∈ t,π i*v (child (a,i))|^p) ≤ B*(∑ a ∈ T,w a*|v a|^p) at hh
    have h := ENNReal.ofReal_le_ofReal hh
    rw [heq, ENNReal.ofReal_mul hB, heq] at h
    exact h.trans (mul_le_mul_right (sum_le_tsum T) _)
  have h := power_to_norm _ _ _ p hp0 hpow
  rw [ENNReal.ofReal_rpow_of_nonneg hB (by positivity : 0 ≤ 1/p)] at h
  exact h

/-- Real weighted sequence norm triangle inequality, proved by identifying
the sequence norm with Lp on the weighted atomic measure. -/
theorem weightedNorm_triangle {W : Type*} (w : W → ℝ≥0∞) (u v : W → ℝ)
    (p : ℝ) (hp : 1 ≤ p) :
    weightedNorm w (fun a => u a+v a) p ≤ weightedNorm w u p+weightedNorm w v p := by
  let _ : MeasurableSpace W := ⊤
  let _ : DiscreteMeasurableSpace W := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let μ : Measure W := Measure.sum (fun a => w a • Measure.dirac a)
  have hp0 : 0 < p := by linarith
  have heq (f : W → ℝ) : weightedNorm w f p = eLpNorm f (ENNReal.ofReal p) μ := by
    rw [eLpNorm_real_eq f Measurable.of_discrete p hp0]
    unfold weightedNorm μ
    rw [lintegral_sum_measure]
    congr 1
    apply tsum_congr
    intro a
    rw [lintegral_smul_measure, lintegral_dirac' a Measurable.of_discrete]
    rfl
  rw [heq, heq, heq]
  change eLpNorm (u+v) (ENNReal.ofReal p) μ ≤ _
  apply eLpNorm_add_le
  simpa using hp

/-- Extract the real coercivity estimate from finite weighted norm,
triangle inequality and exact Gibbs contraction. -/
theorem weighted_defect_coercivity {W I : Type*} (t : Finset I) (child : W×I ↪ W)
    (w v : W → ℝ) (π : I → ℝ) (l p : ℝ) (hl : 0 < l) (hp : 1 < p)
    (hw : ∀ a, 0 ≤ w a) (hπ : ∀ i ∈ t, 0 ≤ π i)
    (hchild : ∀ a, ∀ i ∈ t, w (child (a,i))=l*w a)
    (hV : weightedNorm (fun a => ENNReal.ofReal (w a)) v p ≠ ⊤)
    (hE : weightedNorm (fun a => ENNReal.ofReal (w a)) (fun a => v a-∑ i ∈ t, π i*v (child (a,i))) p ≠ ⊤) :
    (1-(massFactor t π p l)^(1/p))*(weightedNorm (fun a => ENNReal.ofReal (w a)) v p).toReal ≤
      (weightedNorm (fun a => ENNReal.ofReal (w a)) (fun a => v a-∑ i ∈ t, π i*v (child (a,i))) p).toReal := by
  let P := fun a => ∑ i ∈ t, π i*v (child (a,i))
  let ww := fun a => ENNReal.ofReal (w a)
  let B := (massFactor t π p l)^(1/p)
  have hB : 0 ≤ B := Real.rpow_nonneg (div_nonneg
    (Real.rpow_nonneg (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hπ i hi) _)) _) hl.le) _
  have hcont : weightedNorm ww P p ≤ ENNReal.ofReal B*weightedNorm ww v p :=
    weighted_operator_norm t child w v π l p hl hp hw hπ hchild
  have hP : weightedNorm ww P p ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) hcont
  have hsum : (fun a => (v a-P a)+P a) = v := by funext a; ring
  have htri := weightedNorm_triangle ww (fun a => v a-P a) P p hp.le
  rw [hsum] at htri
  have htr := (ENNReal.toReal_le_toReal hV (ENNReal.add_ne_top.mpr ⟨hE,hP⟩)).2 htri
  have hcr := (ENNReal.toReal_le_toReal hP (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)).2 hcont
  rw [ENNReal.toReal_add hE hP] at htr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at hcr
  change (1-B)*(weightedNorm ww v p).toReal ≤ (weightedNorm ww (fun a => v a-P a) p).toReal
  nlinarith only [htr,hcr]

#print axioms weighted_operator_norm
#print axioms weightedNorm_triangle
#print axioms weighted_defect_coercivity
end
end HardyGlobalOperatorNorm

end AvkhadievHardyProblem8
