module

public import problems.steinerberger_distance_variance.lean.ConvexPotential
public import problems.steinerberger_distance_variance.lean.DistanceMoments
public import problems.steinerberger_distance_variance.lean.LowDimFinalAlgebra

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
namespace DistanceVariance.BallReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def avgD (μ ν : Measure E) := ∫ x, ∫ y, dist x y ∂ν ∂μ
def varD (μ : Measure E) := variance (fun p:E×E => dist p.1 p.2) (μ.prod μ)
def potential (μ : Measure E) (x : E) := ∫ y, dist x y ∂μ

omit [Nontrivial E] in
private lemma first (μ : Measure E) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : E => ‖x‖^2) μ) : Integrable (fun x : E=>‖x‖) μ := by
  refine ((integrable_const (1:ℝ)).add h2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  change ‖‖x‖‖ ≤ 1 + ‖x‖^2
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith only [sq_nonneg (‖x‖ - 1/2)]

omit [Nontrivial E] in
private lemma joint (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E=>‖x‖^2) μ) (hν : Integrable (fun x : E=>‖x‖^2) ν) :
    Integrable (fun p : E×E=>‖p.1-p.2‖) (μ.prod ν) :=
  (((first μ hμ).comp_fst ν).add ((first ν hν).comp_snd μ)).mono' (by fun_prop)
    (ae_of_all _ fun p => by simpa using norm_sub_le p.1 p.2)

omit [Nontrivial E] in
/-- The nonlocal variational comparison derived for arbitrary actual centered probability laws.
Returns integrability as well as a lower bound against the law's exact distance variance. -/
theorem pair_variational_lower (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E=>‖x‖^2) μ) (hν : Integrable (fun x : E=>‖x‖^2) ν)
    (mμ : ∫ x:E, x ∂μ = 0) (mν : ∫ x:E, x ∂ν = 0) (u : E) (hu : ‖u‖=1) (c : ℝ) :
    let e := avgD μ μ; let b := avgD ν ν; let w := fun x:E => ‖x‖^2-2*e*potential ν x-c
    Integrable w μ ∧ Integrable w ν ∧
    (e-b)^2 + 2*((∫ x, w x ∂μ)-(∫ x, w x ∂ν)) ≤ varD μ - varD ν := by
  let e:=avgD μ μ; let b:=avgD ν ν
  let w := fun x:E => ‖x‖^2-2*e*potential ν x-c
  have en : 0 ≤ e := integral_nonneg (fun _=>integral_nonneg (fun _=>dist_nonneg))
  have iP (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : Integrable (fun x:E=>‖x‖^2) ρ) :
      Integrable (potential ν) ρ := by
    change Integrable (fun x => ∫ y, dist x y ∂ν) ρ
    simp_rw [dist_eq_norm]; exact (joint ρ ν hρ hν).integral_prod_left
  have iw (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : Integrable (fun x:E=>‖x‖^2) ρ) : Integrable w ρ :=
    (hρ.sub ((iP ρ hρ).const_mul (2*e))).sub (integrable_const _)
  have ew (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : Integrable (fun x:E=>‖x‖^2) ρ) :
      ∫ x, w x ∂ρ = (∫ x, ‖x‖^2 ∂ρ)-2*e*avgD ρ ν-c := by
    have iL : Integrable (fun x:E=>‖x‖^2-2*e*potential ν x) ρ := hρ.sub ((iP ρ hρ).const_mul _)
    dsimp [w]; rw [integral_sub iL (integrable_const c),
      integral_sub hρ ((iP ρ hρ).const_mul (2*e)),integral_const_mul, integral_const]
    simp [potential,avgD]
  have H := EuclideanNegativeType.euclidean_distance_negative_type μ ν (first μ hμ) (first ν hν) u hu
  rw [integral_prod _ (joint μ μ hμ hμ),integral_prod _ (joint ν ν hν hν), integral_prod _ (joint μ ν hμ hν)] at H
  have H' : e+b ≤ 2*avgD μ ν := by simpa only [e,b,avgD,dist_eq_norm] using H
  have V1 := centered_pair_variance μ hμ mμ
  have V2 := centered_pair_variance ν hν mν
  change varD μ = 2*(∫ x, ‖x‖^2 ∂μ) - e^2 at V1
  change varD ν = 2*(∫ x, ‖x‖^2 ∂ν) - b^2 at V2
  refine ⟨iw μ hμ,iw ν hν,?_⟩
  change (e-b)^2+2*((∫ x, w x ∂μ)-(∫ x, w x ∂ν)) ≤ varD μ - varD ν
  rw [ew μ hμ,ew ν hν,V1,V2]
  dsimp only [b] at H' ⊢
  nlinarith only [mul_le_mul_of_nonneg_left H' en]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Strict bathtub comparison when the inner endpoint of a convex squared-radius potential
lies strictly below its value on the unit sphere; null-set uniqueness is built in. -/
theorem strict_ball_bathtub (μ : Measure E) (S : Set E) (hS : MeasurableSet S)
    (hS1 : μ S=1) (hB1 : μ (ball (0:E) 1)=1) (f : ℝ→ℝ) (hf : ConvexOn ℝ (Ici 0) f)
    (h0 : f 0 < f 1) (hne : ¬ S =ᵐ[μ] ball (0:E) 1)
    (iS : IntegrableOn (fun x:E=>f (‖x‖^2)-f 1) S μ)
    (iB : IntegrableOn (fun x:E=>f (‖x‖^2)-f 1) (ball 0 1) μ) :
    ∫ x in ball 0 1, (f (‖x‖^2)-f 1) ∂μ < ∫ x in S, (f (‖x‖^2)-f 1) ∂μ := by
  classical
  let B : Set E := ball 0 1
  let g := fun x:E => f (‖x‖^2)-f 1
  have hin : ∀ t, 0 ≤ t → t < 1 → f t < f 1 := by
    intro t ht ht1
    have H := hf.2 (show (0:ℝ) ∈ Ici 0 by simp) (show (1:ℝ) ∈ Ici 0 by simp)
      (sub_nonneg.mpr ht1.le) ht (show (1-t)+t=1 by ring)
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at H
    nlinarith only [H,mul_pos (sub_pos.mpr ht1) (sub_pos.mpr h0)]
  have hout := (ConvexPotential.capped_unit_sign hf le_rfl (sub_nonpos.mpr h0.le)
    ((hin (1/3) (by norm_num) (by norm_num)).le)).2
  have hB (x:E) (hx:x∈B) : g x<0 := by
    have hnorm : ‖x‖ < 1 := by simpa [B,mem_ball,dist_zero_right] using hx
    exact sub_neg.mpr (hin _ (sq_nonneg _) (by nlinarith [sq_lt_sq' (by linarith [norm_nonneg x] : -1 < ‖x‖) hnorm]))
  have houtB (x:E) (hx:x∉B) : 0 ≤ g x := by
    have hnorm : 1 ≤ ‖x‖ := by simpa [B,mem_ball,dist_zero_right] using hx
    exact sub_nonneg.mpr (hout _ (by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hnorm]))
  have mono : ∀ x, B.indicator g x ≤ S.indicator g x := by
    intro x; by_cases h : x∈B <;> by_cases k : x∈S
    · simp [h,k]
    · simpa [h,k] using (hB x h).le
    · simpa [h,k] using (houtB x h)
    · simp [h,k]
  have IB := iB.integrable_indicator measurableSet_ball
  have IS := iS.integrable_indicator hS
  have strict : (∫ x, B.indicator g x ∂μ) < ∫ x, S.indicator g x ∂μ := by
    refine lt_of_le_of_ne (integral_mono IB IS mono) ?_
    intro H
    have Eq := (integral_eq_iff_of_ae_le IB IS (ae_of_all _ mono)).mp H
    have Hrev : B =ᵐ[μ] S := by
      apply ae_eq_of_ae_subset_of_measure_ge _ (le_of_eq (hS1.trans hB1.symm)) measurableSet_ball.nullMeasurableSet (by simp [hS1])
      filter_upwards [Eq] with x hx
      intro h; by_contra k
      change B.indicator g x = S.indicator g x at hx
      rw [indicator_of_mem h,indicator_of_notMem k] at hx
      exact (hB x h).ne hx
    apply hne
    filter_upwards [Hrev] with x hx
    exact hx.symm
  dsimp only [B] at strict
  rw [integral_indicator measurableSet_ball,integral_indicator hS] at strict
  exact strict

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Sign-only bathtub inequality with strictness whenever mass is missing in the ball
and the pointwise sign on its interior is strict. No radial monotonicity needed. -/
theorem sign_bathtub (μ : Measure E) (S : Set E) (hS : MeasurableSet S)
    (hS1 : μ S=1) (hB1 : μ (ball (0:E) 1)=1) (g : E→ℝ)
    (hin : ∀ x∈ball (0:E) 1, g x ≤ 0) (hout : ∀ x∉ball (0:E) 1, 0 ≤ g x)
    (iS : IntegrableOn g S μ) (iB : IntegrableOn g (ball 0 1) μ) :
    (∫ x in ball 0 1, g x ∂μ) ≤ ∫ x in S, g x ∂μ ∧
    ((∀ x∈ball (0:E) 1,g x < 0) → (¬ S =ᵐ[μ] ball (0:E) 1) →
       (∫ x in ball 0 1, g x ∂μ) < ∫ x in S, g x ∂μ) := by
  classical
  let B : Set E := ball 0 1
  have mono : ∀ x, B.indicator g x ≤ S.indicator g x := by
    intro x; by_cases h : x∈B <;> by_cases k : x∈S
    · simp [h,k]
    · simpa [h,k] using hin x h
    · simpa [h,k] using hout x h
    · simp [h,k]
  have IB := iB.integrable_indicator measurableSet_ball
  have IS := iS.integrable_indicator hS
  have H := integral_mono IB IS mono
  rw [integral_indicator measurableSet_ball,integral_indicator hS] at H
  refine ⟨H,?_⟩
  intro hi hne
  refine lt_of_le_of_ne H ?_
  intro Heq
  rw [←integral_indicator measurableSet_ball,←integral_indicator hS] at Heq
  have Eq := (integral_eq_iff_of_ae_le IB IS (ae_of_all _ mono)).mp Heq
  have Hrev : B =ᵐ[μ] S := by
    apply ae_eq_of_ae_subset_of_measure_ge _ (le_of_eq (hS1.trans hB1.symm)) measurableSet_ball.nullMeasurableSet (by simp [hS1])
    filter_upwards [Eq] with x hx; intro h; by_contra k
    change B.indicator g x = S.indicator g x at hx
    rw [indicator_of_mem h,indicator_of_notMem k] at hx
    exact (hi x h).ne hx
  apply hne; filter_upwards [Hrev] with x hx; exact hx.symm

#print axioms pair_variational_lower
#print axioms strict_ball_bathtub
#print axioms sign_bathtub
end DistanceVariance.BallReduction
