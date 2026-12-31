module
public import problems.ornstein_uhlenbeck_torsion.lean.SymWitnessBounds
public import problems.ornstein_uhlenbeck_torsion.lean.SymProcessData
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set MeasureTheory

theorem sym_product_of_bounds {d : ℕ} {u : HDPoint d → ℝ}
    (hC : (299/100:ℝ)<u (symCenter d)) (hM0 : 0≤u (symMid d))
    (hM : u (symMid d)<161/100) (hR : (89/100:ℝ)<u (symRight d)) :
    u (symMid d)^2 < u (symCenter d)*u (symRight d) := by
  have hleft := pow_lt_pow_left₀ hM hM0 (by norm_num : (2:ℕ)≠0)
  have hright : (299/100:ℝ)*(89/100) < u (symCenter d)*u (symRight d) := by
    apply mul_lt_mul_of_pos_left hR (by norm_num : 0<(299/100:ℝ)) |>.trans_le
    exact mul_le_mul_of_nonneg_right hC.le (by linarith)
  norm_num at hleft hright
  linarith

theorem sym_not_logConcave_of_product {d : ℕ} {u : HDPoint d → ℝ}
    (hu : HDOUPositiveTorsion (symDomain d) u)
    (hprod : u (symMid d)^2 < u (symCenter d)*u (symRight d)) :
    ¬ ConcaveOn ℝ (symDomain d) (fun p => Real.log (u p)) := by
  intro hc
  have hC := hu.positive _ (symCenter_mem d)
  have hM := hu.positive _ (symMid_mem d)
  have hR := hu.positive _ (symRight_mem d)
  have ha : 0 ≤ (1/2:ℝ) := by norm_num
  have hab : (1/2:ℝ)+(1/2)=1 := by norm_num
  have hh := hc.2 (symCenter_mem d) (symRight_mem d) ha ha hab
  rw [← sym_midpoint d] at hh
  change (1/2:ℝ)*Real.log (u (symCenter d))+(1/2:ℝ)*Real.log (u (symRight d)) ≤
    Real.log (u (symMid d)) at hh
  have hl := Real.log_lt_log (pow_pos hM 2) hprod
  rw [Real.log_pow,Real.log_mul hC.ne' hR.ne'] at hl
  norm_num at hl
  linarith

theorem sym_not_powerConcave_of_product {d : ℕ} {u : HDPoint d → ℝ}
    (hu : HDOUPositiveTorsion (symDomain d) u)
    (hprod : u (symMid d)^2 < u (symCenter d)*u (symRight d))
    {a : ℝ} (ha : 0 < a) :
    ¬ ConcaveOn ℝ (symDomain d) (fun p => u p ^ a) := by
  intro hc
  have hC := hu.positive _ (symCenter_mem d)
  have hM := hu.positive _ (symMid_mem d)
  have hR := hu.positive _ (symRight_mem d)
  have hh0 : 0 ≤ (1/2:ℝ) := by norm_num
  have hab : (1/2:ℝ)+(1/2)=1 := by norm_num
  have hh := hc.2 (symCenter_mem d) (symRight_mem d) hh0 hh0 hab
  rw [← sym_midpoint d] at hh
  change (1/2:ℝ)*(u (symCenter d)^a)+(1/2:ℝ)*(u (symRight d)^a) ≤
    u (symMid d)^a at hh
  have hm := Real.rpow_lt_rpow (sq_nonneg (u (symMid d))) hprod ha
  rw [pow_two,Real.mul_rpow hM.le hM.le,Real.mul_rpow hC.le hR.le] at hm
  have hCp := Real.rpow_nonneg hC.le a
  have hMp := Real.rpow_nonneg hM.le a
  have hRp := Real.rpow_nonneg hR.le a
  have hs : (u (symCenter d)^a+u (symRight d)^a)^2 ≤
      (2*(u (symMid d)^a))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  nlinarith [sq_nonneg (u (symCenter d)^a-u (symRight d)^a)]

/-- Complete original negative answer, with the additional central-symmetry
property.  The same example destroys all positive power concavity. -/
def SymConclusion (d : ℕ) : Prop :=
  IsOpen (symDomain d) ∧ Convex ℝ (symDomain d) ∧ Bornology.IsBounded (symDomain d) ∧
  (symDomain d).Nonempty ∧ (∀ p : HDPoint d, p∈symDomain d ↔ -p∈symDomain d) ∧
  ∃ u : HDPoint d → ℝ, HDOUPositiveTorsion (symDomain d) u ∧
    (299/100:ℝ)<u (symCenter d) ∧ u (symMid d)<161/100 ∧
    (89/100:ℝ)<u (symRight d) ∧
    u (symMid d)^2 < u (symCenter d)*u (symRight d) ∧
    (¬ ConcaveOn ℝ (symDomain d) (fun p => Real.log (u p))) ∧
    (¬ ConcaveOn ℝ (symDomain d) (fun p => Real.sqrt (u p))) ∧
    ∀ a : ℝ, 0<a → ¬ ConcaveOn ℝ (symDomain d) (fun p => u p ^ a)

/-- Nguyen–Stancu (arXiv:2610.31405v1, §1) square-root and logarithmic
concavity questions are both refuted by a centrally symmetric bounded convex
domain in every Euclidean dimension at least 10^22+1.  No cone-specific
stochastic estimate is assumed: the four input bundles are the ordinary
Gaussian/Doob data of the OU process, the generic killed Markov property,
transverse rotational invariance, and the classical Dirichlet representation.
All moment, concentration, stopping, and arithmetic bounds used for this
conclusion are established in the imported modules. -/
theorem nguyen_stancu_symmetric_log_sqrt_refuted_all_large_dimensions
    {α : Type*} [MeasurableSpace α] {d : ℕ} {μ : Measure α}
    [IsProbabilityMeasure μ]
    (hd : (10^22:ℝ) ≤ (d:ℝ)+1)
    (noise : ℝ → α → HDPoint d)
    (H : HDDrivingFacts d μ noise)
    (M : HDKilledMarkov d μ noise)
    (R : HDTransverseRotationInvariant d μ noise)
    (E : HDClassicalRepresentation d μ noise) : SymConclusion d := by
  let F := canonicalSymFamily d μ noise H M R
  obtain ⟨u,hu,huRep⟩ := E (symDomain d) (symDomain_open d) (symDomain_convex d)
    (symDomain_bounded d) (symDomain_nonempty d)
  have he (x : ℝ) (hp : hdPoint d x 0 ∈ symDomain d) :
      u (hdPoint d x 0) = (symMeanExit (F.process x 0 le_rfl)).toReal := by
    have hX : (F.process x 0 le_rfl).X =
        (fun t ω => scaledX d (ouPath d noise (hdPoint d x 0) t ω)) := by
      funext t ω
      change canonicalX d noise x 0 t ω = _
      simp [canonicalX,canonicalStart]
    have hQ : (F.process x 0 le_rfl).Q =
        (fun t ω => scaledQ d (ouPath d noise (hdPoint d x 0) t ω)) := by
      funext t ω
      change canonicalQ d noise x 0 t ω = _
      simp [canonicalQ,canonicalStart]
    rw [huRep _ hp]
    unfold symMeanExit
    simp only [hX,hQ,←sym_euclidean_exit_eq]
  have hC : (299/100:ℝ)<u (symCenter d) := by
    rw [symCenter,he 0 (symCenter_mem d)]
    exact sym_center_mean_lower F hd
  have hM : u (symMid d)<161/100 := by
    rw [symMid,he (1/10) (symMid_mem d)]
    exact sym_mid_mean_upper F hd
  have hR : (89/100:ℝ)<u (symRight d) := by
    rw [symRight,he (1/5) (symRight_mem d)]
    exact sym_right_mean_lower F hd
  have hprod := sym_product_of_bounds hC (hu.positive _ (symMid_mem d)).le hM hR
  have hpow : ∀ a : ℝ, 0<a → ¬ConcaveOn ℝ (symDomain d) (fun p=>u p^a) :=
    fun a ha=>sym_not_powerConcave_of_product hu hprod ha
  have hsqrt : ¬ConcaveOn ℝ (symDomain d) (fun p=>Real.sqrt (u p)) := by
    simpa only [Real.sqrt_eq_rpow] using hpow (1/2) (by norm_num)
  exact ⟨symDomain_open d,symDomain_convex d,symDomain_bounded d,symDomain_nonempty d,
    symDomain_symmetric d,u,hu,hC,hM,hR,hprod,sym_not_logConcave_of_product hu hprod,hsqrt,hpow⟩

def symWitnessIndex : ℕ := 10^22-1

theorem symWitnessIndex_size : symWitnessIndex+2 = 10^22+1 := by
  norm_num [symWitnessIndex]

theorem symWitnessIndex_threshold : (10^22:ℝ) ≤ (symWitnessIndex:ℝ)+1 := by
  norm_num [symWitnessIndex]

/-- An explicit finite ambient dimension, 10^22+1. -/
theorem nguyen_stancu_symmetric_log_sqrt_refuted
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (noise : ℝ → α → HDPoint symWitnessIndex)
    (H : HDDrivingFacts symWitnessIndex μ noise)
    (M : HDKilledMarkov symWitnessIndex μ noise)
    (R : HDTransverseRotationInvariant symWitnessIndex μ noise)
    (E : HDClassicalRepresentation symWitnessIndex μ noise) :
    SymConclusion symWitnessIndex :=
  nguyen_stancu_symmetric_log_sqrt_refuted_all_large_dimensions
    symWitnessIndex_threshold noise H M R E

end OrnsteinUhlenbeckTorsion
