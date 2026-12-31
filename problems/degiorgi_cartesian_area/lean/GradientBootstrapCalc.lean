module

public import problems.degiorgi_cartesian_area.lean.GradientBootstrapCutoffGeometry
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

namespace DeGiorgiCartesian

open Set Metric
noncomputable section

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- First/second derivatives of a C² map in a concrete direction. -/
lemma fderiv_eval_fderiv (f : E → Y) (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const v)]
  simp

/-- Exact ordinary second-derivative composition rule. -/
lemma fderiv₂_comp_apply (f : Y → Z) (g : E → Y)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x u v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x u v =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x u v) := by
  have hdf := hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hdg := hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he : (fun y => fderiv ℝ (f ∘ g) y v) =
      fun y => fderiv ℝ f (g y) (fderiv ℝ g y v) := by
    funext y
    rw [fderiv_comp y (hdf _) (hdg _)]
    rfl
  have hcomp : DifferentiableAt ℝ (fun y => fderiv ℝ f (g y)) x :=
    (hddf (g x)).comp x (hdg x)
  have hev : DifferentiableAt ℝ (fun y => fderiv ℝ g y v) x :=
    (hddg x).clm_apply (differentiableAt_const v)
  rw [← fderiv_eval_fderiv (f ∘ g) (hf.comp hg) x u v,he,fderiv_clm_apply hcomp hev]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [fderiv_eval_fderiv g hg]
  have h : fderiv ℝ (fun y => fderiv ℝ f (g y)) x =
      (fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp x (hddf (g x)) (hdg x)
  rw [h]
  simp [add_comm]

theorem fderiv₂_comp_norm (f : Y → Z) (g : E → Y)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ g)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (g x)‖ * ‖fderiv ℝ g x‖^2 +
      ‖fderiv ℝ f (g x)‖ * ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro u v
  rw [fderiv₂_comp_apply f g hf hg x u v]
  let a := ‖fderiv ℝ (fderiv ℝ f) (g x)‖
  let b := ‖fderiv ℝ g x‖
  let c := ‖fderiv ℝ f (g x)‖
  let d := ‖fderiv ℝ (fderiv ℝ g) x‖
  have hu := (fderiv ℝ g x).le_opNorm u
  have hv := (fderiv ℝ g x).le_opNorm v
  have h1 := (fderiv ℝ (fderiv ℝ f) (g x)).le_opNorm₂ (fderiv ℝ g x u) (fderiv ℝ g x v)
  have h2 := (fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ u v
  have h3 := (fderiv ℝ f (g x)).le_opNorm (fderiv ℝ (fderiv ℝ g) x u v)
  have hlo : ‖fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x u) (fderiv ℝ g x v)‖ ≤
      a*(b*‖u‖)*(b*‖v‖) := h1.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hu (by positivity)) hv
        (norm_nonneg _) (by positivity))
  have hhi : ‖fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x u v)‖ ≤
      c*(d*‖u‖*‖v‖) := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add hlo hhi).trans_eq (by ring))

/-- Exact second derivative of the product of two scalar functions. -/
lemma fderiv₂_mul_apply (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y*g y)) x u v =
      f x * fderiv ℝ (fderiv ℝ g) x u v +
      fderiv ℝ f x u * fderiv ℝ g x v +
      fderiv ℝ f x v * fderiv ℝ g x u +
      fderiv ℝ (fderiv ℝ f) x u v * g x := by
  have hdf := hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hdg := hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he : (fun y => fderiv ℝ (fun y => f y*g y) y v) =
      fun y => f y * fderiv ℝ g y v + fderiv ℝ f y v * g y := by
    funext y
    rw [fderiv_fun_mul (hdf y) (hdg y)]
    simp [mul_comm]
  have hfv : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x :=
    (hddf x).clm_apply (differentiableAt_const v)
  have hgv : DifferentiableAt ℝ (fun y => fderiv ℝ g y v) x :=
    (hddg x).clm_apply (differentiableAt_const v)
  rw [← fderiv_eval_fderiv (fun y => f y*g y) (hf.mul hg) x u v,he]
  have H := ((hdf x).hasFDerivAt.mul hgv.hasFDerivAt).add (hfv.hasFDerivAt.mul (hdg x).hasFDerivAt)
  have heq : fderiv ℝ (fun y => f y * fderiv ℝ g y v + fderiv ℝ f y v * g y) x =
      (f x • fderiv ℝ (fun y => fderiv ℝ g y v) x + fderiv ℝ g x v • fderiv ℝ f x) +
      (fderiv ℝ f x v • fderiv ℝ g x + g x • fderiv ℝ (fun y => fderiv ℝ f y v) x) := by
    convert H.fderiv using 1
  rw [heq]
  simp [fderiv_eval_fderiv f hf,fderiv_eval_fderiv g hg]
  ring

theorem fderiv_mul_norm (f g : E → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : E) :
    ‖fderiv ℝ (fun y => f y*g y) x‖ ≤
      ‖f x‖*‖fderiv ℝ g x‖ + ‖g x‖*‖fderiv ℝ f x‖ := by
  rw [fderiv_fun_mul (hf x) (hg x)]
  exact (norm_add_le _ _).trans (add_le_add
    (ContinuousLinearMap.opNorm_smul_le _ _) (ContinuousLinearMap.opNorm_smul_le _ _))

theorem fderiv₂_mul_norm (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun y => f y*g y)) x‖ ≤
      ‖f x‖*‖fderiv ℝ (fderiv ℝ g) x‖ +
      2*‖fderiv ℝ f x‖*‖fderiv ℝ g x‖ +
      ‖g x‖*‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro u v
  rw [fderiv₂_mul_apply f g hf hg x u v]
  let a := f x * fderiv ℝ (fderiv ℝ g) x u v
  let b := fderiv ℝ f x u * fderiv ℝ g x v
  let c := fderiv ℝ f x v * fderiv ℝ g x u
  let d := fderiv ℝ (fderiv ℝ f) x u v * g x
  have hnorm : ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have ha : ‖a‖ ≤ ‖f x‖*(‖fderiv ℝ (fderiv ℝ g) x‖*‖u‖*‖v‖) := by
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ u v) (norm_nonneg _)
  have hb : ‖b‖ ≤ (‖fderiv ℝ f x‖*‖u‖)*(‖fderiv ℝ g x‖*‖v‖) := by
    dsimp only [b]
    rw [norm_mul]
    exact mul_le_mul ((fderiv ℝ f x).le_opNorm u) ((fderiv ℝ g x).le_opNorm v)
      (norm_nonneg _) (by positivity)
  have hc : ‖c‖ ≤ (‖fderiv ℝ f x‖*‖v‖)*(‖fderiv ℝ g x‖*‖u‖) := by
    dsimp only [c]
    rw [norm_mul]
    exact mul_le_mul ((fderiv ℝ f x).le_opNorm v) ((fderiv ℝ g x).le_opNorm u)
      (norm_nonneg _) (by positivity)
  have hd : ‖d‖ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖*‖u‖*‖v‖)*‖g x‖ := by
    dsimp only [d]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ u v) (norm_nonneg _)
  exact hnorm.trans ((add_le_add (add_le_add (add_le_add ha hb) hc) hd).trans_eq (by ring))

end
end DeGiorgiCartesian
