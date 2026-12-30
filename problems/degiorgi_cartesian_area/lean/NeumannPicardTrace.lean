module

public import problems.degiorgi_cartesian_area.lean.NeumannPicardInputs
public import problems.degiorgi_cartesian_area.lean.VariationalSobolev

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace BigOperators

theorem continuous_tensorTrace {n k : ℕ} :
    Continuous (tensorTrace : HessMat n k → TargetPoint k) := by
  have heq : tensorTrace = fun H : HessMat n k =>
      WithLp.toLp 2 (fun i : Fin k => ∑ j : Fin n, H (i,j,j)) := by
    funext H
    ext i
    exact tensorTrace_apply H i
  rw [heq]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ (fun j hj =>
    PiLp.continuous_apply 2 (fun _ : Fin k × Fin n × Fin n => ℝ) (i,j,j))

theorem norm_tensorTrace_le {n k : ℕ} (H : HessMat n k) :
    ‖tensorTrace H‖ ≤ (n:ℝ) * ‖H‖ := by
  unfold tensorTrace
  calc
    ‖∑ j, matColumn (hessSlice H j) j‖ ≤ ∑ j, ‖matColumn (hessSlice H j) j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖H‖ := Finset.sum_le_sum
      (fun j hj => (norm_matColumn_le _ _).trans (norm_hessSlice_le _ _))
    _ = _ := by simp

theorem memLp_tensorTrace {n k : ℕ} {c : DomainPoint n} {R : ℝ} {p : ℝ≥0∞}
    {H : DomainPoint n → HessMat n k} (h : MemLp H p (ballMeasure c R)) :
    MemLp (fun x => tensorTrace (H x)) p (ballMeasure c R) :=
  h.of_le_mul (continuous_tensorTrace.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ (fun x => norm_tensorTrace_le (H x)))

theorem memLp_excess {n k : ℕ} {c : DomainPoint n} {R : ℝ} {p : ℝ≥0∞}
    {B : AreaMat n k → AreaMat n k} {η : ℝ}
    (hBc : Continuous B) (hBl : ∀ A A', ‖B A - B A'‖ ≤ η * ‖A-A'‖)
    {f g : DomainPoint n → AreaMat n k}
    (hf : MemLp f p (ballMeasure c R)) (hg : MemLp g p (ballMeasure c R)) :
    MemLp (fun x => B (f x) - B (g x)) p (ballMeasure c R) :=
  (hf.sub hg).of_le_mul
    ((hBc.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
      (hBc.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    (ae_of_all _ (fun x => hBl (f x) (g x)))

theorem memLp_excess_single {n k : ℕ} {c : DomainPoint n} {R : ℝ} {p : ℝ≥0∞}
    {B : AreaMat n k → AreaMat n k} {η : ℝ}
    (hBc : Continuous B) (hBl : ∀ A A', ‖B A - B A'‖ ≤ η * ‖A-A'‖)
    {f : DomainPoint n → AreaMat n k} (hf : MemLp f p (ballMeasure c R)) :
    MemLp (B ∘ f) p (ballMeasure c R) := by
  have hm := memLp_excess hBc hBl hf (MemLp.zero (ε := AreaMat n k))
  have hc : MemLp (fun _ : DomainPoint n => B 0) p (ballMeasure c R) :=
    MemLp.of_bound aestronglyMeasurable_const ‖B 0‖ (ae_of_all _ fun _ => le_rfl)
  have heq : (B ∘ f) = (fun x => B (f x) - B ((0 : DomainPoint n → AreaMat n k) x)) +
      (fun _ => B 0) := by
    funext x
    simp
  rw [heq]
  exact hm.add hc

/-- Subtracting Green's identity for the excess flux from the Poisson identity
leaves the linear Picard weak equation with the original right-hand side. -/
theorem picard_weak_equation {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    {G P : DomainPoint n → AreaMat n k} {h d f : DomainPoint n → TargetPoint k}
    (hG : MemLp G 2 (ballMeasure c R)) (hP : MemLp P 2 (ballMeasure c R))
    (hh : MemLp h 2 (ballMeasure c R)) (hd : MemLp d 2 (ballMeasure c R))
    (hf_eq : f =ᵐ[ballMeasure c R] h-d)
    (hgreenG : GreenIdentity c R G f) (hgreenP : GreenIdentity c R P d) :
    GreenIdentity c R (G+P) h := by
  intro φ hφ
  have g1 := hgreenG φ hφ
  have g2 := hgreenP φ hφ
  have heq : (∫ x, ⟪G x, φ.grad x⟫_ℝ + ⟪f x, φ.value x⟫_ℝ ∂ballMeasure c R) =
      (∫ x, ⟪G x, φ.grad x⟫_ℝ + ⟪(h-d) x, φ.value x⟫_ℝ ∂ballMeasure c R) := by
    apply integral_congr_ae
    filter_upwards [hf_eq] with x hx
    rw [hx]
  rw [heq] at g1
  have aG := integrable_inner_memLp hG hφ.2.1
  have aP := integrable_inner_memLp hP hφ.2.1
  have ah := integrable_inner_memLp hh hφ.1
  have ad := integrable_inner_memLp hd hφ.1
  have eq1 := integral_add aG (ah.sub ad)
  have eq2 := integral_sub ah ad
  have eq3 := integral_add aP ad
  have eq4 := integral_add (aG.add aP) ah
  have eq5 := integral_add aG aP
  simp only [Pi.sub_apply, Pi.add_apply] at eq1 eq2 eq3 eq4 eq5
  simp only [Pi.sub_apply, inner_sub_left] at g1
  rw [eq1, eq2] at g1
  rw [eq3] at g2
  simp only [Pi.add_apply, inner_add_left]
  rw [eq4, eq5]
  linarith

end DeGiorgiCartesian
