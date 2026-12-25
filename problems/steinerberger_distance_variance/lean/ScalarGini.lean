module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open MeasureTheory Function Set
namespace DistanceVariance.ScalarGini

def rankSign (x y : ℝ) : ℝ := if x < y then -1 else if y < x then 1 else 0

private lemma rankTriple (x y z : ℝ) :
    rankSign x y * rankSign x z + rankSign y z * rankSign y x +
      rankSign z x * rankSign z y ≤ 1 := by
  rcases lt_trichotomy x y with hxy|hxy|hxy <;>
    rcases lt_trichotomy y z with hyz|hyz|hyz <;>
    rcases lt_trichotomy x z with hxz|hxz|hxz <;>
    first | linarith | simp_all [rankSign, lt_asymm]

private lemma signBound (x y : ℝ) : ‖rankSign x y‖ ≤ 1 := by
  rcases lt_trichotomy x y with h|h|h <;> simp [rankSign,h,lt_asymm]

private lemma anti (x y : ℝ) : rankSign y x = -rankSign x y := by
  rcases lt_trichotomy x y with h|h|h <;> simp_all [rankSign,lt_asymm]

private lemma abs_rank (x y : ℝ) : |x-y| = (x-y)*rankSign x y := by
  rcases lt_trichotomy x y with h|h|h
  · simp [rankSign, h, abs_of_nonpos (sub_nonpos.mpr h.le)]
  · simp [h]
  · simp [rankSign, h, not_lt_of_gt h, abs_of_nonneg (sub_nonneg.mpr h.le)]

@[fun_prop] private lemma measurable_sign {A : Type*} [MeasurableSpace A]
    {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => rankSign (f x) (g x)) := by
  unfold rankSign
  exact Measurable.ite (measurableSet_lt hf hg) measurable_const
      (Measurable.ite (measurableSet_lt hg hf) measurable_const measurable_const)

private def rot : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc

private lemma rot_inv (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ w, f (rot w) ∂μ.prod (μ.prod μ) = ∫ w, f w ∂μ.prod (μ.prod μ) := by
  have h : MeasurePreserving rot (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).comp Measure.measurePreserving_swap
  exact h.integral_comp rot.measurableEmbedding f

private def tri (w : ℝ × ℝ × ℝ) : ℝ := rankSign w.1 w.2.1 * rankSign w.1 w.2.2

private lemma tri_int (μ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure μ]
    (p : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ) : Integrable (fun w => tri (p w)) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((show Measurable tri by unfold tri; fun_prop).comp p.measurable).aestronglyMeasurable
  · exact ae_of_all _ fun w => by
      unfold tri
      rw [norm_mul]
      simpa using mul_le_mul (signBound (p w).1 (p w).2.1) (signBound (p w).1 (p w).2.2)
        (norm_nonneg _) zero_le_one

def score (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ y, rankSign x y ∂μ

private lemma score_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (score μ) := by
  exact (show Measurable fun u : ℝ × ℝ => rankSign u.1 u.2 by fun_prop).stronglyMeasurable.integral_prod_right'.measurable

private lemma score_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : ‖score μ x‖ ≤ 1 := by
  simpa [score] using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ (signBound x))

/-- The expected squared signed rank is at most 1/3, without atomlessness. -/
theorem score_moment_le (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    3 * (∫ x, (score μ x)^2 ∂μ) ≤ 1 := by
  let ν := μ.prod (μ.prod μ)
  have i0 : Integrable tri ν := tri_int ν (MeasurableEquiv.refl _)
  have i1 := tri_int ν rot
  have i2 := tri_int ν (rot.trans rot)
  have h := integral_mono ((i0.add i1).add i2) (integrable_const (1:ℝ))
    (fun (w:ℝ×ℝ×ℝ) => rankTriple w.1 w.2.1 w.2.2)
  have hlin : (∫ w, tri w + tri (rot w) + tri ((rot.trans rot) w) ∂ν) =
      (∫ w, tri w ∂ν) + (∫ w, tri (rot w) ∂ν) + ∫ w, tri ((rot.trans rot) w) ∂ν :=
    (integral_add (i0.add i1) i2).trans (congrArg (fun z : ℝ => z + ∫ w, tri ((rot.trans rot) w) ∂ν) (integral_add i0 i1))
  change (∫ w, tri w + tri (rot w) + tri ((rot.trans rot) w) ∂ν) ≤ ∫ _, (1:ℝ) ∂ν at h
  rw [hlin] at h
  have e1 : ∫ w, tri (rot w) ∂ν = ∫ w, tri w ∂ν := rot_inv μ tri
  have e2 : ∫ w, tri ((rot.trans rot) w) ∂ν = ∫ w, tri w ∂ν :=
    (rot_inv μ (fun w => tri (rot w))).trans e1
  rw [e2, e1] at h
  have h0 : ∫ w, tri w ∂ν = ∫ x, (score μ x)^2 ∂μ := by
    change (∫ w, tri w ∂μ.prod (μ.prod μ)) = _
    rw [integral_prod _ i0]
    apply integral_congr_ae; filter_upwards with x
    exact (integral_prod_mul (fun y => rankSign x y) (fun z => rankSign x z)).trans (sq (score μ x)).symm
  rw [h0] at h; simpa [ν] using (show 3*(∫ x, score μ x^2 ∂μ) ≤ ∫ _, (1:ℝ) ∂ν by linarith)

/-- The sharp Gini mean-difference upper bound for an arbitrary real probability law
with finite second moment. Choosing c equal to the mean gives the variance form. -/
theorem gini_sq_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (h1 : Integrable (fun x : ℝ => x-c) μ)
    (h2 : Integrable (fun x : ℝ => (x-c)^2) μ) :
    3 * (∫ p : ℝ × ℝ, |p.1-p.2| ∂μ.prod μ)^2 ≤ 4 * ∫ x, (x-c)^2 ∂μ := by
  let ν := μ.prod μ
  let F := fun (p : ℝ × ℝ) => (p.1-c)*rankSign p.1 p.2
  let G := fun (p : ℝ × ℝ) => (p.2-c)*rankSign p.2 p.1
  have iF : Integrable F ν := (h1.comp_fst μ).mul_bdd
    (show Measurable fun p : ℝ × ℝ => rankSign p.1 p.2 by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun p => signBound p.1 p.2)
  have iG : Integrable G ν := (h1.comp_snd μ).mul_bdd
    (show Measurable fun p : ℝ × ℝ => rankSign p.2 p.1 by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun p => signBound p.2 p.1)
  let e := ∫ p : ℝ×ℝ, |p.1-p.2| ∂ν
  let J := ∫ x, (x-c)*score μ x ∂μ
  have eF : ∫ p, F p ∂ν = J := by
    change (∫ p, F p ∂μ.prod μ) = J
    rw [integral_prod _ iF]; apply integral_congr_ae; filter_upwards with x
    exact integral_const_mul (x-c) (fun y : ℝ => rankSign x y)
  have eG : ∫ p, G p ∂ν = ∫ p, F p ∂ν := integral_prod_swap F
  have Je : e = 2*J := by
    calc
      e = ∫ p, F p + G p ∂ν := by
        apply integral_congr_ae; filter_upwards with p
        dsimp [F,G]; rw [abs_rank, anti p.1 p.2]; ring
      _ = _ := by rw [integral_add iF iG, eG, eF]; ring
  have Is : Integrable (fun x => (score μ x)^2) μ := by
    apply (integrable_const (1:ℝ)).mono' ((score_meas μ).pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun x => by simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (score_bound μ x) 2
  have Ix : Integrable (fun x => (x-c)*score μ x) μ :=
    h1.mul_bdd (score_meas μ).aestronglyMeasurable (ae_of_all _ (score_bound μ))
  let t := 3*e/2
  have quad : 0 ≤ (∫ x, (x-c)^2 ∂μ) - 2*t*J + t^2*(∫ x, (score μ x)^2 ∂μ) := by
    have H := integral_nonneg (μ := μ) (fun (x:ℝ) => sq_nonneg (x-c-t*score μ x))
    have heq : (fun x : ℝ => (x-c-t*score μ x)^2) =
        fun x => (x-c)^2 - (2*t)*((x-c)*score μ x) + t^2*(score μ x)^2 := by funext x; ring
    rw [heq] at H
    have add := integral_add (h2.sub (Ix.const_mul (2*t))) (Is.const_mul (t^2))
    rw [show (∫ x, (x-c)^2 - (2*t)*((x-c)*score μ x) + t^2*(score μ x)^2 ∂μ) = _ from add] at H
    simp only [Pi.sub_apply] at H
    rw [integral_sub h2 (Ix.const_mul (2*t)), integral_const_mul, integral_const_mul] at H
    exact H
  have bound := mul_le_mul_of_nonneg_left (score_moment_le μ) (sq_nonneg t)
  change 3*e^2 ≤ 4*_
  rw [show J = e/2 by linarith] at quad
  dsimp [t] at bound quad
  nlinarith only [bound, quad]

#print axioms score_moment_le
#print axioms gini_sq_le
end DistanceVariance.ScalarGini
