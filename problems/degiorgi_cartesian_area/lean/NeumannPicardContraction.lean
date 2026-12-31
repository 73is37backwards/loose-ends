module

public import problems.degiorgi_cartesian_area.lean.NeumannPicardStep

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

/-- Compare the next *linear* iterate directly against the original weak
solution, testing the difference of the equations with their difference.
No regularity of the original solution is used. -/
theorem neumann_picard_contraction {n k : ℕ} (c : DomainPoint n) (R : ℝ)
    (u v w : SobolevField n k)
    (hu : W1 c R 2 u) (hv : W1 c R 2 v) (hw : W1 c R 2 w)
    (B : AreaMat n k → AreaMat n k) (η : ℝ≥0)
    (hBc : Continuous B) (hBl : LipschitzWith η B)
    (h : DomainPoint n → TargetPoint k) (hh : MemLp h 2 (ballMeasure c R))
    (hWeak : GreenIdentity c R (u.grad + B ∘ u.grad) h)
    (hStep : GreenIdentity c R (w.grad + B ∘ v.grad) h) :
    normP c R 2 (w.grad-u.grad) ≤ (η:ℝ) * normP c R 2 (v.grad-u.grad) := by
  let φ := w.sub u
  have hφ : W1 c R 2 φ := W1.sub (by norm_num) hw hu
  let f := w.grad - u.grad
  let g := fun x => B (v.grad x) - B (u.grad x)
  have hf : MemLp f 2 (ballMeasure c R) := hw.2.1.sub hu.2.1
  have hg := memLp_excess hBc hBl.norm_sub_le hv.2.1 hu.2.1
  have hg' : MemLp g 2 (ballMeasure c R) := hg
  have hU := memLp_excess_single hBc hBl.norm_sub_le hu.2.1
  have hV := memLp_excess_single hBc hBl.norm_sub_le hv.2.1
  have hWFlux := hw.2.1.add hV
  have hUFlux := hu.2.1.add hU
  have eW := hStep φ hφ
  have eU := hWeak φ hφ
  have hWW := integrable_inner_memLp hWFlux hφ.2.1
  have hUU := integrable_inner_memLp hUFlux hφ.2.1
  have hhh := integrable_inner_memLp hh hφ.1
  have eSub := integral_sub (hWW.add hhh) (hUU.add hhh)
  have e := integral_add (integrable_inner_memLp hf hf) (integrable_inner_memLp hg' hf)
  have heq : (fun x => ⟪f x,f x⟫_ℝ + ⟪g x,f x⟫_ℝ) =
      (fun x => ⟪(w.grad + B ∘ v.grad) x, φ.grad x⟫_ℝ + ⟪h x,φ.value x⟫_ℝ) -
      (fun x => ⟪(u.grad + B ∘ u.grad) x, φ.grad x⟫_ℝ + ⟪h x,φ.value x⟫_ℝ) := by
    funext x
    simp only [f,g,φ,SobolevField.sub_grad,Pi.sub_apply,Pi.add_apply,Function.comp_apply,inner_add_left,inner_sub_left]
    ring
  have e' : (∫ x, ⟪f x,f x⟫_ℝ ∂ballMeasure c R) +
      (∫ x, ⟪g x,f x⟫_ℝ ∂ballMeasure c R) = 0 := by
    simp only [Pi.add_apply] at e eSub
    rw [← e]
    change (∫ x, (fun x => ⟪f x,f x⟫_ℝ + ⟪g x,f x⟫_ℝ) x ∂ballMeasure c R) = 0
    rw [heq]
    simp only [Pi.add_apply] at eW eU
    rw [eW,eU,sub_zero] at eSub
    exact eSub
  have henergy := lpNorm_le_of_energy_identity hf hg' e'
  have hg_bound : normP c R 2 g ≤ (η:ℝ) * normP c R 2 (v.grad-u.grad) :=
    lpNorm_le_mul η.coe_nonneg hg'.aestronglyMeasurable (hv.2.1.sub hu.2.1)
      (ae_of_all _ fun x => hBl.norm_sub_le (v.grad x) (u.grad x))
  exact (show normP c R 2 f ≤ normP c R 2 g from henergy).trans hg_bound

end DeGiorgiCartesian
