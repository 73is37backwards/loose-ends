module

public import problems.degiorgi_cartesian_area.lean.VariationalFidelity

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix BigOperators

/-- The unit target direction in the derivative of radial projection. -/
noncomputable def targetDirection {k : ℕ} (a : TargetPoint k) : Fin k → ℝ :=
  fun i => (‖a‖⁻¹ • a) i

theorem targetDirection_unit {k : ℕ} {a : TargetPoint k} (ha : ‖a‖ ≠ 0) :
    targetDirection a ⬝ᵥ targetDirection a = 1 := by
  have hn : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ ha]
  have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin k => ℝ) (‖a‖⁻¹ • a)
  rw [hn] at hsq
  simp only [one_pow, Real.norm_eq_abs, sq_abs] at hsq
  simpa [targetDirection, dotProduct, pow_two] using hsq.symm

/-- Actual radial projection gradient: identity on the closed clipping ball
(including the level set, by Sobolev locality), scaled tangential projection outside. -/
noncomputable def clipField {n k : ℕ} (σ : ℝ) (u : SobolevField n k) : SobolevField n k :=
  ⟨fun x => radialClip σ (u.value x),
    fun x => if ‖u.value x‖ ≤ σ then u.grad x else
      (σ / ‖u.value x‖) • areaFromMatrix
        ((1 - Matrix.vecMulVec (targetDirection (u.value x)) (targetDirection (u.value x))) * areaMatrix (u.grad x))⟩

/-- Standard Sobolev chain rule for radial projection, with locality on the
level set. The actual representative on the level set is the original gradient. -/
def ClipChainInput (n k : ℕ) : Prop :=
  ∀ c R σ (u : SobolevField n k), 0 < R → 0 < σ → W1 c R 2 u → W1 c R 2 (clipField σ u)

theorem clipField_bound {n k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (u : SobolevField n k) (x : DomainPoint n) :
    ‖(clipField σ u).value x‖ ≤ σ :=
  radialClip_norm_le hσ (u.value x)

/-- Convex and orthogonally invariant regularization makes clipping decrease
the derivative density, by the explicit Householder calculation. -/
theorem clipField_density_le {n k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {F : AreaMat n k → ℝ} (hInv : AreaInvariant F) (hConv : ConvexOn ℝ Set.univ F)
    (u : SobolevField n k) (x : DomainPoint n) :
    F ((clipField σ u).grad x) ≤ F (u.grad x) := by
  change F (if ‖u.value x‖ ≤ σ then u.grad x else _) ≤ F (u.grad x)
  split_ifs with hx
  · rfl
  · have hn : 0 < ‖u.value x‖ := lt_of_le_of_lt hσ (lt_of_not_ge hx)
    exact radial_clip_density hInv hConv _ _ (targetDirection_unit hn.ne') _
      (div_nonneg hσ hn.le) ((div_le_one hn).2 (lt_of_not_ge hx).le)

theorem clipField_cost_le {n k : ℕ} {c : DomainPoint n} {R ε σ : ℝ}
    (hσ : 0 ≤ σ) {F : AreaMat n k → ℝ} (hInv : AreaInvariant F) (hConv : ConvexOn ℝ Set.univ F)
    {g : DomainPoint n → TargetPoint k}
    (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ) (u : SobolevField n k) :
    regularizedCost c R ε F g (clipField σ u) ≤ regularizedCost c R ε F g u := by
  unfold regularizedCost
  apply lintegral_mono_ae
  filter_upwards [hgb] with x hx
  apply ENNReal.ofReal_le_ofReal
  exact add_le_add (clipField_density_le hσ hInv hConv u x)
    (radialClip_smoothFidelity_le hσ ε (u.value x) (g x) hx)

end DeGiorgiCartesian
