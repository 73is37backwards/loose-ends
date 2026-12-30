module

public import problems.degiorgi_cartesian_area.lean.VariationalDirectMethod
public import problems.degiorgi_cartesian_area.lean.VariationalEuler
public import problems.degiorgi_cartesian_area.lean.AreaSupportTangent

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

set_option maxHeartbeats 1500000

/-- Ordinary weak sequential compactness of bounded W¹,² sequences on a ball.
The weak limits are tested against arbitrary L² fields; distributional-gradient
compatibility is included, as in the closed-subspace description of W¹,².
No minimizer or nonlinear regularity is assumed in this input. -/
def SobolevWeakCompactnessInput (n k : ℕ) : Prop :=
  ∀ c R (u : ℕ → SobolevField n k), 0 < R →
    (∀ j, W1 c R 2 (u j)) →
    (∃ C : ℝ, ∀ j,
      (∫ x, ‖(u j).value x‖^2 ∂ballMeasure c R) +
      (∫ x, ‖(u j).grad x‖^2 ∂ballMeasure c R) ≤ C) →
    ∃ (v : SobolevField n k) (s : ℕ → ℕ),
      W1 c R 2 v ∧ StrictMono s ∧
      (∀ q : DomainPoint n → TargetPoint k, MemLp q 2 (ballMeasure c R) →
        Tendsto (fun j => ∫ x, ⟪q x,(u (s j)).value x⟫_ℝ ∂ballMeasure c R)
          atTop (𝓝 (∫ x, ⟪q x,v.value x⟫_ℝ ∂ballMeasure c R))) ∧
      (∀ q : DomainPoint n → AreaMat n k, MemLp q 2 (ballMeasure c R) →
        Tendsto (fun j => ∫ x, ⟪q x,(u (s j)).grad x⟫_ℝ ∂ballMeasure c R)
          atTop (𝓝 (∫ x, ⟪q x,v.grad x⟫_ℝ ∂ballMeasure c R)))

/-- The nonnegative real energy of an actual Sobolev field. -/
noncomputable def regularizedRealCost {n k : ℕ} (c : DomainPoint n) (R ε : ℝ)
    (F : AreaMat n k → ℝ) (g : DomainPoint n → TargetPoint k) (u : SobolevField n k) : ℝ :=
  ∫ x, F (u.grad x) + smoothFidelity ε (u.value x) (g x) ∂ballMeasure c R

theorem regularizedRealCost_nonneg {n k : ℕ} {c : DomainPoint n} {R ε : ℝ}
    {F : AreaMat n k → ℝ} (hF : ∀ A, 0 ≤ F A)
    (g : DomainPoint n → TargetPoint k) (u : SobolevField n k) :
    0 ≤ regularizedRealCost c R ε F g u :=
  integral_nonneg fun x => add_nonneg (hF (u.grad x)) (smoothFidelity_nonneg ε (u.value x) (g x))

/-- The integrated supporting-plane inequality. Both coefficient fields
at the limiting field are L², so weak convergence suffices, with no external
nonlinear lower-semicontinuity or compact embedding premise. -/
theorem regularizedRealCost_tangent {n k : ℕ} {c : DomainPoint n} {R ε L : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L)
    {F : AreaMat n k → ℝ} {D : AreaMat n k → AreaMat n k}
    (hF : ∀ A, 0 ≤ F A) (hConv : ConvexOn ℝ Set.univ F)
    (hDc : Continuous D) (hD : ∀ A, HasFDerivAt F (innerSL ℝ (D A)) A)
    (hLip : ∀ A B, ‖D A-D B‖ ≤ L*‖A-B‖)
    {g : DomainPoint n → TargetPoint k} (hg : Integrable g (ballMeasure c R))
    (u v : SobolevField n k) (hu : W1 c R 2 u) (hv : W1 c R 2 v) :
    regularizedRealCost c R ε F g u +
      ((∫ x, ⟪D (u.grad x), v.grad x⟫_ℝ ∂ballMeasure c R) -
       (∫ x, ⟪D (u.grad x), u.grad x⟫_ℝ ∂ballMeasure c R)) +
      ((∫ x, ⟪fidelityGradient ε (u.value x) (g x), v.value x⟫_ℝ ∂ballMeasure c R) -
       (∫ x, ⟪fidelityGradient ε (u.value x) (g x), u.value x⟫_ℝ ∂ballMeasure c R))
      ≤ regularizedRealCost c R ε F g v := by
  let μ := ballMeasure c R
  let A := fun x => D (u.grad x)
  let B := fun x => fidelityGradient ε (u.value x) (g x)
  have hA := density_gradient_memLp hDc hLip hu.2.1
  have hB := fidelityGradient_memLp hε hu.1.aestronglyMeasurable hg.1
  have Iu := (density_integrable hL hF hD hLip hu.2.1).add
      (smoothFidelity_integrable hε.le (hu.1.integrable (by norm_num)) hg)
  have Iv := (density_integrable hL hF hD hLip hv.2.1).add
      (smoothFidelity_integrable hε.le (hv.1.integrable (by norm_num)) hg)
  have IA1 := integrable_inner_L2 hA hv.2.1
  have IA2 := integrable_inner_L2 hA hu.2.1
  have IB1 := integrable_inner_L2 hB hv.1
  have IB2 := integrable_inner_L2 hB hu.1
  have hpt : ∀ x, F (u.grad x) + smoothFidelity ε (u.value x) (g x) +
      (⟪A x,v.grad x⟫_ℝ - ⟪A x,u.grad x⟫_ℝ) +
      (⟪B x,v.value x⟫_ℝ - ⟪B x,u.value x⟫_ℝ) ≤
      F (v.grad x) + smoothFidelity ε (v.value x) (g x) := by
    intro x
    have h₁ := convexOn_tangent hConv (Set.mem_univ (u.grad x)) (Set.mem_univ (v.grad x))
      (hD (u.grad x))
    have h₂ := smoothFidelity_tangent hε (u.value x) (g x) (v.value x)
    simp only [innerSL_apply_apply, inner_sub_right] at h₁ h₂
    dsimp [A,B]
    linarith
  have hh := integral_mono ((Iu.add (IA1.sub IA2)).add (IB1.sub IB2)) Iv hpt
  rw [integral_add' (Iu.add (IA1.sub IA2)) (IB1.sub IB2),
      integral_add' Iu (IA1.sub IA2), integral_sub' IA1 IA2, integral_sub' IB1 IB2] at hh
  exact hh

/-- Radial clipping before taking a minimizing subsequence gives the L²
bound on values. Quadratic coercivity controls the gradients; the integrated
supporting plane passes the energy to the weak limit. A final clipping
chooses an everywhere bounded representative of a global minimizer.
This is the direct method proved from ordinary weak compactness alone. -/
theorem clipped_minimizer_from_compactness {n k : ℕ}
    (hCompact : SobolevWeakCompactnessInput n k) (hChain : ClipChainInput n k)
    {c : DomainPoint n} {R ε σ L : ℝ} (hR : 0 < R) (hε : 0 < ε) (hσ : 0 < σ)
    {F : AreaMat n k → ℝ} {D : AreaMat n k → AreaMat n k}
    (hInv : AreaInvariant F) (hConv : ConvexOn ℝ Set.univ F)
    (hF0 : ∃ m > 0, ∀ P, 0 ≤ F P ∧ m * ‖P‖^2 ≤ F P)
    (hL : 0 ≤ L) (hDc : Continuous D)
    (hD : ∀ A, HasFDerivAt F (innerSL ℝ (D A)) A)
    (hLip : ∀ A B, ‖D A-D B‖ ≤ L*‖A-B‖)
    {g : DomainPoint n → TargetPoint k} (hg : AEStronglyMeasurable g (ballMeasure c R))
    (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ) :
    ∃ u : SobolevField n k, W1 c R 2 u ∧ regularizedCost c R ε F g u < ⊤ ∧
      (∀ x, ‖u.value x‖ ≤ σ) ∧
      ∀ v : SobolevField n k, W1 c R 2 v →
        regularizedCost c R ε F g u ≤ regularizedCost c R ε F g v := by
  obtain ⟨m,hm,hF0⟩ := hF0
  have hF : ∀ P, 0 ≤ F P := fun P => (hF0 P).1
  let μ := ballMeasure c R
  let E := regularizedRealCost c R ε F g
  let S : Set ℝ := {r | ∃ u : SobolevField n k, W1 c R 2 u ∧ E u = r}
  let a := sInf S
  have hS : S.Nonempty := ⟨E (SobolevField.zero n k),_,W1.zero _ _ _,rfl⟩
  have hSb : BddBelow S := ⟨0,fun r ⟨u,_,hur⟩ => hur ▸ regularizedRealCost_nonneg hF g u⟩
  have hEge (u : SobolevField n k) (hu : W1 c R 2 u) : a ≤ E u :=
    csInf_le hSb ⟨u,hu,rfl⟩
  have ha : 0 ≤ a := le_csInf hS fun r ⟨u,_,hur⟩ => hur ▸ regularizedRealCost_nonneg hF g u
  have hgI := (MemLp.of_bound (p := 2) hg σ hgb).integrable (by norm_num)
  have hEq (u : SobolevField n k) (hu : W1 c R 2 u) :
      regularizedCost c R ε F g u = ENNReal.ofReal (E u) :=
    regularizedCost_real hε.le hL hF hD hLip hgI u hu
  have hdelta (j : ℕ) : 0 < (1:ℝ)/(j+1) := by positivity
  have hnear (j : ℕ) : ∃ u : SobolevField n k, W1 c R 2 u ∧ E u < a + 1/(j+1) := by
    obtain ⟨r,⟨u,hu,hur⟩,hr⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right a (hdelta j))
    exact ⟨u,hu,hur ▸ hr⟩
  choose w hw hnear using hnear
  let u := fun j => clipField σ (w j)
  have hu (j : ℕ) : W1 c R 2 (u j) := hChain c R σ (w j) hR hσ (hw j)
  have hclip (j : ℕ) : E (u j) ≤ E (w j) := by
    have hh := clipField_cost_le (ε := ε) hσ.le hInv hConv hgb (w j)
    change regularizedCost c R ε F g (u j) ≤ regularizedCost c R ε F g (w j) at hh
    rw [hEq _ (hu j), hEq _ (hw j)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (regularizedRealCost_nonneg hF g (w j))).mp hh
  have hupper (j : ℕ) : E (u j) ≤ a + 1/(j+1) := (hclip j).trans (hnear j).le
  have hB (j : ℕ) : E (u j) ≤ a + 1 := by
    have hj : (1:ℝ)/(j+1) ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg j))
    linarith [hupper j]
  have hvB (j : ℕ) :
      (∫ x, ‖(u j).value x‖^2 ∂μ) ≤ σ^2 * μ.real Set.univ := by
    have I := (memLp_two_iff_integrable_sq_norm (hu j).1.aestronglyMeasurable).mp (hu j).1
    have h := integral_mono I (integrable_const (σ^2)) (fun x => by
      have hb := clipField_bound hσ.le (w j) x
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2)
    simpa [integral_const,smul_eq_mul,mul_comm] using h
  have hgB (j : ℕ) :
      (∫ x, ‖(u j).grad x‖^2 ∂μ) ≤ (a+1)/m := by
    have I := (memLp_two_iff_integrable_sq_norm (hu j).2.1.aestronglyMeasurable).mp (hu j).2.1
    have J := (density_integrable hL hF hD hLip (hu j).2.1).add
      (smoothFidelity_integrable hε.le ((hu j).1.integrable (by norm_num)) hgI)
    have h := integral_mono (I.const_mul m) J (fun x =>
      ((hF0 ((u j).grad x)).2).trans (le_add_of_nonneg_right (smoothFidelity_nonneg _ _ _)))
    rw [integral_const_mul] at h
    change m * (∫ x, ‖(u j).grad x‖^2 ∂μ) ≤ E (u j) at h
    exact (le_div_iff₀ hm).2 (by linarith [hB j])
  obtain ⟨v,s,hv,hs,hwv,hwg⟩ := hCompact c R u hR hu
    ⟨σ^2 * μ.real Set.univ + (a+1)/m,fun j => add_le_add (hvB j) (hgB j)⟩
  let A := fun x => D (v.grad x)
  let B := fun x => fidelityGradient ε (v.value x) (g x)
  have hA := density_gradient_memLp hDc hLip hv.2.1
  have hB2 := fidelityGradient_memLp hε hv.1.aestronglyMeasurable hg
  have hlimA : Tendsto (fun j => (∫ x, ⟪A x,(u (s j)).grad x⟫_ℝ ∂μ) -
      (∫ x, ⟪A x,v.grad x⟫_ℝ ∂μ)) atTop (𝓝 0) := by
    simpa [μ] using (hwg A hA).sub (tendsto_const_nhds (x := ∫ x, ⟪A x,v.grad x⟫_ℝ ∂μ))
  have hlimB : Tendsto (fun j => (∫ x, ⟪B x,(u (s j)).value x⟫_ℝ ∂μ) -
      (∫ x, ⟪B x,v.value x⟫_ℝ ∂μ)) atTop (𝓝 0) := by
    simpa [μ] using (hwv B hB2).sub (tendsto_const_nhds (x := ∫ x, ⟪B x,v.value x⟫_ℝ ∂μ))
  have hlim : Tendsto (fun j => E v +
      ((∫ x, ⟪A x,(u (s j)).grad x⟫_ℝ ∂μ) -
       (∫ x, ⟪A x,v.grad x⟫_ℝ ∂μ)) +
      ((∫ x, ⟪B x,(u (s j)).value x⟫_ℝ ∂μ) -
       (∫ x, ⟪B x,v.value x⟫_ℝ ∂μ))) atTop (𝓝 (E v)) := by
    simpa using ((tendsto_const_nhds (x := E v)).add hlimA).add hlimB
  have hlim2 : Tendsto (fun j => a+1/((s j:ℕ)+1 : ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop)
  have hmin : E v ≤ a := le_of_tendsto_of_tendsto' hlim hlim2 (fun j =>
    (regularizedRealCost_tangent hε hL hF hConv hDc hD hLip hgI v (u (s j)) hv (hu (s j))).trans
      (hupper (s j)))
  have hglobal : ∀ w : SobolevField n k, W1 c R 2 w →
      regularizedCost c R ε F g v ≤ regularizedCost c R ε F g w := by
    intro w hw
    rw [hEq _ hv,hEq _ hw]
    exact ENNReal.ofReal_le_ofReal (hmin.trans (hEge w hw))
  have hc := clipField_cost_le (ε := ε) hσ.le hInv hConv hgb v
  refine ⟨clipField σ v,hChain c R σ v hR hσ hv,hc.trans_lt ?_,
    clipField_bound hσ.le v,fun w hw=>hc.trans (hglobal w hw)⟩
  rw [hEq _ hv]
  exact ENNReal.ofReal_lt_top

#print axioms regularizedRealCost_tangent
#print axioms clipped_minimizer_from_compactness

end DeGiorgiCartesian
