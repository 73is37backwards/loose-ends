module
public import problems.erdos_fejes_toth_two_nearest.lean.Defs
@[expose] public section

namespace EFTNearest
open scoped BigOperators

variable {n : ℕ} {p : Fin n → Point}

noncomputable def delta (d : NearestData p) (i : Fin n) : ℝ :=
  (d.b i - d.a i) / 4

noncomputable def radius (d : NearestData p) (i : Fin n) : ℝ :=
  (d.a i + d.b i) / 4

noncomputable def shiftedCenter (d : NearestData p) (i : Fin n) : Point :=
  p i + (delta d i / d.a i) • (p i - p (d.first i))

theorem delta_nonneg (d : NearestData p) (i : Fin n) : 0 ≤ delta d i := by
  unfold delta
  linarith [d.a_le_b i]

theorem radius_pos (d : NearestData p) (i : Fin n) : 0 < radius d i := by
  unfold radius
  linarith [d.a_pos i, d.a_le_b i]

theorem radius_add_delta (d : NearestData p) (i : Fin n) :
    radius d i + delta d i = d.b i / 2 := by
  unfold radius delta; ring

theorem radius_sub_delta (d : NearestData p) (i : Fin n) :
    radius d i - delta d i = d.a i / 2 := by
  unfold radius delta; ring

theorem nearestSum_eq_twice (d : NearestData p) : nearestSum d = 2 * ∑ i, radius d i := by
  unfold nearestSum radius
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem shifted_displacement (d : NearestData p) (i : Fin n) :
    dist (shiftedCenter d i) (p i) = delta d i := by
  rw [dist_eq_norm, shiftedCenter, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (delta_nonneg d i) (d.a_pos i).le), ← dist_eq_norm, ← d.a_eq]
  exact div_mul_cancel₀ _ (d.a_pos i).ne'

theorem shifted_away (d : NearestData p) (i : Fin n) :
    dist (shiftedCenter d i) (p (d.first i)) = d.a i + delta d i := by
  rw [dist_eq_norm, shiftedCenter]
  have he : p i + (delta d i / d.a i) • (p i - p (d.first i)) - p (d.first i) =
      (1 + delta d i / d.a i) • (p i - p (d.first i)) := by
    rw [add_smul, one_smul]; abel
  rw [he, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [div_nonneg (delta_nonneg d i) (d.a_pos i).le]),
    ← dist_eq_norm, ← d.a_eq]
  rw [add_mul, one_mul, div_mul_cancel₀ _ (d.a_pos i).ne']

private theorem shifted_one_sided (d : NearestData p) {i j : Fin n}
    (hij : i ≠ j) (hf : d.first i = j) (hg : d.first j ≠ i) :
    radius d i + radius d j ≤ dist (shiftedCenter d i) (shiftedCenter d j) := by
  have hbi : d.b j ≤ d.a i := by
    have H := d.other_ge j i hij (Ne.symm hg)
    have ha := d.a_eq i
    rw [hf, dist_comm] at ha
    rwa [← ha] at H
  have hA := shifted_away d i
  rw [hf] at hA
  have hT := dist_triangle (shiftedCenter d i) (shiftedCenter d j) (p j)
  rw [hA, shifted_displacement d j] at hT
  linarith [radius_sub_delta d i, radius_add_delta d j]

private theorem shifted_mutual (d : NearestData p) {i j : Fin n}
    (hf : d.first i = j) (hg : d.first j = i) :
    radius d i + radius d j ≤ dist (shiftedCenter d i) (shiftedCenter d j) := by
  have ha : d.a j = d.a i := by rw [d.a_eq j, hg, dist_comm, ← hf, ← d.a_eq]
  have he : shiftedCenter d i - shiftedCenter d j =
      (1 + delta d i / d.a i + delta d j / d.a i) • (p i - p j) := by
    simp only [shiftedCenter, hf, hg, ha, add_smul, one_smul, smul_sub]
    abel
  have hcoef : 0 ≤ 1 + delta d i / d.a i + delta d j / d.a i := by
    have h1 := div_nonneg (delta_nonneg d i) (d.a_pos i).le
    have h2 := div_nonneg (delta_nonneg d j) (d.a_pos i).le
    linarith
  have hdist : ‖p i - p j‖ = d.a i := by
    rw [← dist_eq_norm, ← hf, ← d.a_eq]
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef, hdist]
  rw [add_mul, add_mul, one_mul, div_mul_cancel₀ _ (d.a_pos i).ne',
    div_mul_cancel₀ _ (d.a_pos i).ne']
  linarith [radius_sub_delta d i, radius_sub_delta d j]

/-- The shifted closed discs have pairwise disjoint interiors (tangency is allowed). -/
theorem shifted_disjoint (d : NearestData p) {i j : Fin n} (hij : i ≠ j) :
    radius d i + radius d j ≤ dist (shiftedCenter d i) (shiftedCenter d j) := by
  by_cases hf : d.first i = j
  · by_cases hg : d.first j = i
    · exact shifted_mutual d hf hg
    · exact shifted_one_sided d hij hf hg
  · by_cases hg : d.first j = i
    · rw [add_comm, dist_comm]
      exact shifted_one_sided d hij.symm hg hf
    · have hbi := d.other_ge i j hij.symm (Ne.symm hf)
      have hbj := d.other_ge j i hij (Ne.symm hg)
      rw [dist_comm (p j) (p i)] at hbj
      have H1 := dist_triangle (p i) (shiftedCenter d i) (p j)
      rw [dist_comm (p i) (shiftedCenter d i), shifted_displacement d i] at H1
      have H2 := dist_triangle (shiftedCenter d i) (shiftedCenter d j) (p j)
      rw [shifted_displacement d j] at H2
      linarith [radius_add_delta d i,radius_add_delta d j]

/-- Each shifted disc lies within the half-second-neighbour ball about its original point. -/
theorem shifted_contained (d : NearestData p) (i : Fin n) :
    Metric.closedBall (shiftedCenter d i) (radius d i) ⊆ Metric.closedBall (p i) (d.b i / 2) := by
  intro x hx
  simp only [Metric.mem_closedBall] at hx ⊢
  have H := dist_triangle x (shiftedCenter d i) (p i)
  rw [shifted_displacement d i] at H
  linarith [radius_add_delta d i]

end EFTNearest
