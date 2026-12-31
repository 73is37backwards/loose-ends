module

public import problems.degiorgi_cartesian_area.lean.VariationalSobolev
public import problems.degiorgi_cartesian_area.lean.ReflectionClipping

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace

private theorem smoothFidelity_sq {k : ℕ} (ε : ℝ) (a b : TargetPoint k) :
    smoothFidelity ε a b ^ 2 = ε^2 + ‖a-b‖^2 :=
  Real.sq_sqrt (by positivity)

theorem smoothFidelity_nonneg {k : ℕ} (ε : ℝ) (a b : TargetPoint k) :
    0 ≤ smoothFidelity ε a b := Real.sqrt_nonneg _

theorem smoothFidelity_pos {k : ℕ} {ε : ℝ} (hε : 0 < ε) (a b : TargetPoint k) :
    0 < smoothFidelity ε a b := Real.sqrt_pos.2 (by positivity)

theorem norm_le_smoothFidelity {k : ℕ} (ε : ℝ) (a b : TargetPoint k) :
    ‖a-b‖ ≤ smoothFidelity ε a b := by
  nlinarith [smoothFidelity_sq ε a b, smoothFidelity_nonneg ε a b, norm_nonneg (a-b)]

theorem smoothFidelity_le_norm_add {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (a b : TargetPoint k) :
    smoothFidelity ε a b ≤ ‖a-b‖ + ε := by
  nlinarith [smoothFidelity_sq ε a b, smoothFidelity_nonneg ε a b, norm_nonneg (a-b),
    mul_nonneg (norm_nonneg (a-b)) hε]

theorem fidelityGradient_norm_le {k : ℕ} {ε : ℝ} (hε : 0 < ε) (a b : TargetPoint k) :
    ‖fidelityGradient ε a b‖ ≤ 1 := by
  rw [fidelityGradient, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (smoothFidelity_pos hε a b), ← div_eq_inv_mul]
  exact (div_le_one (smoothFidelity_pos hε a b)).2 (norm_le_smoothFidelity ε a b)

/-- The supporting plane of the smoothed Euclidean fidelity. -/
theorem smoothFidelity_tangent {k : ℕ} {ε : ℝ} (hε : 0 < ε) (a b v : TargetPoint k) :
    smoothFidelity ε a b + ⟪fidelityGradient ε a b, v-a⟫_ℝ ≤ smoothFidelity ε v b := by
  let x := a-b
  let y := v-b
  let A := smoothFidelity ε a b
  let B := smoothFidelity ε v b
  have Ap : 0 < A := smoothFidelity_pos hε a b
  have Bp : 0 < B := smoothFidelity_pos hε v b
  have Asq : A^2 = ε^2 + ‖x‖^2 := smoothFidelity_sq ε a b
  have Bsq : B^2 = ε^2 + ‖y‖^2 := smoothFidelity_sq ε v b
  have hl : 0 ≤ ε^2 + ‖x‖ * ‖y‖ := by positivity
  have hr : 0 ≤ A*B := by positivity
  have hsq : (ε^2 + ‖x‖*‖y‖)^2 ≤ (A*B)^2 := by
    rw [mul_pow, Asq, Bsq]
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (‖x‖-‖y‖))]
  have hs : ε^2 + ‖x‖*‖y‖ ≤ A*B := by nlinarith
  have hdot : ε^2 + ⟪x,y⟫_ℝ ≤ A*B := by linarith [real_inner_le_norm x y]
  change A + ⟪A⁻¹ • x, v-a⟫_ℝ ≤ B
  have he : v-a = y-x := by dsimp [x,y]; abel
  rw [he, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
  have ht : A + A⁻¹ * (⟪x,y⟫_ℝ - ‖x‖^2) = (ε^2 + ⟪x,y⟫_ℝ) / A := by
    field_simp [Ap.ne']
    linarith
  rw [ht]
  exact (div_le_iff₀ Ap).2 (by rwa [mul_comm B A])

/-- Radial projection onto the closed target ball. -/
noncomputable def radialClip {k : ℕ} (σ : ℝ) (z : TargetPoint k) : TargetPoint k :=
  if ‖z‖ ≤ σ then z else (σ/‖z‖) • z

theorem radialClip_norm_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (z : TargetPoint k) :
    ‖radialClip σ z‖ ≤ σ := by
  rw [radialClip]
  split_ifs with h
  · exact h
  · have hz : 0 < ‖z‖ := lt_of_le_of_lt hσ (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hσ hz.le), div_mul_cancel₀ _ hz.ne']

theorem radialClip_distance_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (z g : TargetPoint k) (hg : ‖g‖ ≤ σ) : ‖radialClip σ z - g‖ ≤ ‖z-g‖ := by
  rw [radialClip]
  split_ifs with hz
  · rfl
  · have hp : 0 < ‖z‖ := lt_of_le_of_lt hσ (lt_of_not_ge hz)
    let t := σ/‖z‖
    have ht : 0 ≤ t := div_nonneg hσ hp.le
    have ht1 : t ≤ 1 := (div_le_one hp).2 (lt_of_not_ge hz).le
    have htN : t * ‖z‖ = σ := div_mul_cancel₀ _ hp.ne'
    have hi : ⟪z,g⟫_ℝ ≤ ‖z‖*σ :=
      (real_inner_le_norm z g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg z))
    have hc : 0 ≤ (1-t) * (‖z‖^2 + t*‖z‖^2 - 2*⟪z,g⟫_ℝ) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right (lt_of_not_ge hz).le (norm_nonneg z),
        congrArg (fun q : ℝ => q*‖z‖) htN]
    change ‖t • z - g‖ ≤ ‖z-g‖
    have hsq : ‖t • z - g‖^2 ≤ ‖z-g‖^2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      nlinarith
    nlinarith [norm_nonneg (t • z-g), norm_nonneg (z-g)]

theorem radialClip_smoothFidelity_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (ε : ℝ)
    (z g : TargetPoint k) (hg : ‖g‖ ≤ σ) :
    smoothFidelity ε (radialClip σ z) g ≤ smoothFidelity ε z g := by
  have h := radialClip_distance_le hσ z g hg
  apply Real.sqrt_le_sqrt
  nlinarith [norm_nonneg (radialClip σ z-g), norm_nonneg (z-g)]

end DeGiorgiCartesian
