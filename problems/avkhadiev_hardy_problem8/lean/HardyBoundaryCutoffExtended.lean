module
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Metric MeasureTheory MeasureTheory.Measure Filter Set
open scoped NNReal Topology
namespace HardyBoundaryCutoff
noncomputable section

/-- Clamping is nonexpansive. -/
def clip (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clip_lipschitz : LipschitzWith 1 clip := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h₁ := abs_max_sub_max_le_max (0:ℝ) (min 1 a) 0 (min 1 b)
  have h₂ := abs_min_sub_min_le_max (1:ℝ) a 1 b
  simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 a - min 1 b))] at h₁
  simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (a-b))] at h₂
  simpa only [clip, Real.dist_eq, NNReal.coe_one, one_mul] using h₁.trans h₂

/-- Boundary cutoff associated to a closed-distance function, Lipschitz even
without a closedness hypothesis on the underlying set. -/
def cutoff {X : Type*} [MetricSpace X] (F : Set X) (ε : ℝ) (x : X) : ℝ :=
  clip ((infDist x F-ε)/ε)

theorem cutoff_nonneg {X : Type*} [MetricSpace X] (F : Set X) (ε : ℝ) (x : X) : 0 ≤ cutoff F ε x := by
  unfold cutoff clip
  exact le_max_left _ _

theorem cutoff_le_one {X : Type*} [MetricSpace X] (F : Set X) (ε : ℝ) (x : X) : cutoff F ε x ≤ 1 := by
  unfold cutoff clip
  exact max_le (by norm_num) (min_le_left _ _)

theorem cutoff_zero {X : Type*} [MetricSpace X] (F : Set X) (ε : ℝ) (he : 0 < ε) (x : X)
    (hx : infDist x F ≤ ε) : cutoff F ε x = 0 := by
  unfold cutoff clip
  have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le
  exact max_eq_left ((min_le_right _ _).trans h)

theorem cutoff_one {X : Type*} [MetricSpace X] (F : Set X) (ε : ℝ) (he : 0 < ε) (x : X)
    (hx : 2*ε ≤ infDist x F) : cutoff F ε x = 1 := by
  unfold cutoff clip
  have h : 1 ≤ (infDist x F-ε)/ε := (le_div_iff₀ he).2 (by linarith)
  rw [min_eq_left h, max_eq_right (by norm_num)]

theorem cutoff_lipschitz {X : Type*} [MetricSpace X] (F : Set X) (ε : ℝ) (he : 0 < ε) :
    LipschitzWith ((1/ε).toNNReal) (cutoff F ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold cutoff
  calc
    _ ≤ dist ((infDist x F-ε)/ε) ((infDist y F-ε)/ε) := by
      simpa only [NNReal.coe_one, one_mul] using clip_lipschitz.dist_le_mul _ _
    _ = dist (infDist x F) (infDist y F) / ε := by
      rw [Real.dist_eq, Real.dist_eq, show (infDist x F-ε)/ε-(infDist y F-ε)/ε =
        (infDist x F-infDist y F)/ε by ring, abs_div, abs_of_pos he]
    _ ≤ dist x y / ε := by
      apply div_le_div_of_nonneg_right _ he.le
      simpa only [NNReal.coe_one, one_mul] using (lipschitz_infDist_pt F).dist_le_mul x y
    _ = ↑((1/ε).toNNReal) * dist x y := by
      rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 1/ε)]
      ring

section Deriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonnegative function has zero derivative at every zero.  Differentiability
is not necessary in the statement because Mathlib assigns zero to fderiv at a
nondifferentiable point. -/
theorem fderiv_zero_at_min (f : E → ℝ) (x : E) (hf : ∀ y, 0 ≤ f y) (hx : f x = 0) :
    fderiv ℝ f x = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Filter.Eventually.of_forall (fun y => hx ▸ hf y)

theorem fderiv_zero_at_max_one (f : E → ℝ) (x : E) (hf : ∀ y, f y ≤ 1) (hx : f x = 1) :
    fderiv ℝ f x = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  exact Filter.Eventually.of_forall (fun y => hx ▸ hf y)

theorem cutoff_fderiv_zero_low (F : Set E) (ε : ℝ) (he : 0 < ε) (x : E)
    (hx : infDist x F ≤ ε) : fderiv ℝ (cutoff F ε) x = 0 :=
  fderiv_zero_at_min _ x (cutoff_nonneg F ε) (cutoff_zero F ε he x hx)

theorem cutoff_fderiv_zero_high (F : Set E) (ε : ℝ) (he : 0 < ε) (x : E)
    (hx : 2*ε ≤ infDist x F) : fderiv ℝ (cutoff F ε) x = 0 :=
  fderiv_zero_at_max_one _ x (cutoff_le_one F ε) (cutoff_one F ε he x hx)

theorem cutoff_fderiv_norm (F : Set E) (ε : ℝ) (he : 0 < ε) (x : E) :
    ‖fderiv ℝ (cutoff F ε) x‖ ≤ 1/ε := by
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (cutoff_lipschitz F ε he)
  rwa [Real.coe_toNNReal _ (by positivity : 0 ≤ 1/ε)] at h

/-- Sharp support localization of the cutoff gradient, including both
transition endpoints. -/
theorem cutoff_weighted_fderiv (F : Set E) (ε : ℝ) (he : 0 < ε) (x : E) :
    infDist x F * ‖fderiv ℝ (cutoff F ε) x‖ ≤
      if ε < infDist x F ∧ infDist x F < 2*ε then 2 else 0 := by
  classical
  by_cases h : ε < infDist x F ∧ infDist x F < 2*ε
  · rw [ite_eq_left h]
    calc
      _ ≤ infDist x F * (1/ε) := mul_le_mul_of_nonneg_left (cutoff_fderiv_norm F ε he x) infDist_nonneg
      _ = infDist x F / ε := by ring
      _ ≤ 2 := (div_le_iff₀ he).2 h.2.le
  · rw [ite_eq_right h]
    by_cases hlow : infDist x F ≤ ε
    · rw [cutoff_fderiv_zero_low F ε he x hlow, norm_zero, mul_zero]
    · have hhigh : 2*ε ≤ infDist x F := le_of_not_gt (fun hlt => h ⟨lt_of_not_ge hlow,hlt⟩)
      rw [cutoff_fderiv_zero_high F ε he x hhigh, norm_zero, mul_zero]

theorem cutoff_weighted_fderiv_indicator (F : Set E) (ε : ℝ) (he : 0 < ε) (x : E) :
    infDist x F * ‖fderiv ℝ (cutoff F ε) x‖ ≤
      (2:ℝ) * ({y | infDist y F ≤ 2*ε} : Set E).indicator (fun _ => 1) x := by
  classical
  have h := cutoff_weighted_fderiv F ε he x
  split_ifs at h with hl
  · rw [Set.indicator_of_mem (show x ∈ {y | infDist y F ≤ 2*ε} from hl.2.le)]
    simpa using h
  · refine h.trans ?_
    by_cases hm : x ∈ ({y | infDist y F ≤ 2*ε} : Set E)
    · rw [Set.indicator_of_mem hm]; norm_num
    · rw [Set.indicator_of_notMem hm]; norm_num

/-- Exact differential product estimate retaining both cutoff factors in the
main term, with additive error terms. -/
theorem triple_product_weighted_fderiv (η χ U : E → ℝ) (x : E) (d : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ η x) (hc : 0 ≤ χ x) (hU : 0 ≤ U x)
    (de : DifferentiableAt ℝ η x) (dc : DifferentiableAt ℝ χ x) (du : DifferentiableAt ℝ U x) :
    d * ‖fderiv ℝ (fun y => η y*χ y*U y) x‖ ≤
      (η x*χ x)*(d*‖fderiv ℝ U x‖) + (η x*U x)*(d*‖fderiv ℝ χ x‖) +
        (χ x*U x)*(d*‖fderiv ℝ η x‖) := by
  have h := ((de.hasFDerivAt.mul dc.hasFDerivAt).mul du.hasFDerivAt).fderiv
  have hd_eq : fderiv ℝ (fun y => η y*χ y*U y) x =
      (η x*χ x) • fderiv ℝ U x + U x • (η x • fderiv ℝ χ x + χ x • fderiv ℝ η x) := h
  rw [hd_eq]
  have hinner : ‖η x • fderiv ℝ χ x + χ x • fderiv ℝ η x‖ ≤
      η x * ‖fderiv ℝ χ x‖ + χ x * ‖fderiv ℝ η x‖ := by
    calc
      _ ≤ ‖η x • fderiv ℝ χ x‖+‖χ x • fderiv ℝ η x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg he] using ContinuousLinearMap.opNorm_smul_le (η x) (fderiv ℝ χ x))
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg hc] using ContinuousLinearMap.opNorm_smul_le (χ x) (fderiv ℝ η x))
  have houter : ‖(η x*χ x) • fderiv ℝ U x + U x • (η x • fderiv ℝ χ x + χ x • fderiv ℝ η x)‖ ≤
      (η x*χ x)*‖fderiv ℝ U x‖ + U x*(η x*‖fderiv ℝ χ x‖+χ x*‖fderiv ℝ η x‖) := by
    calc
      _ ≤ ‖(η x*χ x) • fderiv ℝ U x‖ + ‖U x • (η x • fderiv ℝ χ x + χ x • fderiv ℝ η x)‖ := norm_add_le _ _
      _ ≤ (η x*χ x)*‖fderiv ℝ U x‖ + U x*‖η x • fderiv ℝ χ x + χ x • fderiv ℝ η x‖ :=
        add_le_add (by simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he hc)] using
          ContinuousLinearMap.opNorm_smul_le (η x*χ x) (fderiv ℝ U x))
          (by simpa only [Real.norm_eq_abs, abs_of_nonneg hU] using (ContinuousLinearMap.opNorm_smul_le (U x) (η x • fderiv ℝ χ x + χ x • fderiv ℝ η x)))
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hinner hU)
  calc
    _ ≤ d*((η x*χ x)*‖fderiv ℝ U x‖ + U x*(η x*‖fderiv ℝ χ x‖+χ x*‖fderiv ℝ η x‖)) :=
      mul_le_mul_of_nonneg_left houter hd
    _ = _ := by ring

/-- The cutoffs leave the main Hardy gradient coefficient unchanged. Their
other derivative bounds enter as separate additive errors. -/
theorem profile_cutoff_product_estimate (η χ U : E → ℝ) (x : E) (d C A B : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ η x) (he' : η x ≤ 1) (hc : 0 ≤ χ x) (hc' : χ x ≤ 1) (hU : 0 ≤ U x)
    (de : DifferentiableAt ℝ η x) (dc : DifferentiableAt ℝ χ x) (du : DifferentiableAt ℝ U x)
    (hDU : d*‖fderiv ℝ U x‖ ≤ C*U x) (hDe : d*‖fderiv ℝ η x‖ ≤ A)
    (hDc : d*‖fderiv ℝ χ x‖ ≤ B) :
    d * ‖fderiv ℝ (fun y => η y*χ y*U y) x‖ ≤ C*(η x*χ x*U x) + U x*(A+B) := by
  have ha : 0 ≤ A := (mul_nonneg hd (norm_nonneg _)).trans hDe
  have hb : 0 ≤ B := (mul_nonneg hd (norm_nonneg _)).trans hDc
  calc
    _ ≤ (η x*χ x)*(d*‖fderiv ℝ U x‖)+(η x*U x)*(d*‖fderiv ℝ χ x‖)+(χ x*U x)*(d*‖fderiv ℝ η x‖) :=
      triple_product_weighted_fderiv η χ U x d hd he hc hU de dc du
    _ ≤ (η x*χ x)*(C*U x)+(η x*U x)*B+(χ x*U x)*A := by gcongr
    _ ≤ C*(η x*χ x*U x)+U x*(A+B) := by
      nlinarith [mul_nonneg (show 0 ≤ 1-η x by linarith) (mul_nonneg hU hb),
        mul_nonneg (show 0 ≤ 1-χ x by linarith) (mul_nonneg hU ha)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem cutoff_ae_differentiable (μ : Measure E) [IsAddHaarMeasure μ] (F : Set E) (ε : ℝ) (he : 0 < ε) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (cutoff F ε) x :=
  (cutoff_lipschitz F ε he).ae_differentiableAt

end Deriv

#print axioms clip_lipschitz
#print axioms cutoff_lipschitz
#print axioms cutoff_nonneg
#print axioms cutoff_le_one
#print axioms cutoff_zero
#print axioms cutoff_one
#print axioms fderiv_zero_at_min
#print axioms fderiv_zero_at_max_one
#print axioms cutoff_fderiv_norm
#print axioms cutoff_weighted_fderiv
#print axioms cutoff_weighted_fderiv_indicator
#print axioms cutoff_ae_differentiable
#print axioms triple_product_weighted_fderiv
#print axioms profile_cutoff_product_estimate
end
end HardyBoundaryCutoff

end AvkhadievHardyProblem8
