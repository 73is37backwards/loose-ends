module
public import problems.kpz_busemann_petty_ovr.lean.High
@[expose] public section
open Set
open scoped ENNReal InnerProductSpace
namespace KPZ
def UnconditionalBody {n : ℕ} (A : Set (E n)) : Prop :=
  ∀ x y, (∀ i, |x i| = |y i|) → (x ∈ A ↔ y ∈ A)
structure IsSymmetricConvexBody {n : ℕ} (A : Set (E n)) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  originInterior : (0 : E n) ∈ interior A
  symmetric : ∀ x ∈ A, -x ∈ A
theorem cube_unconditional (n : ℕ) (r : ℝ) : UnconditionalBody (cube n r) := by
  intro x y h
  simp only [cube, mem_ofPred_eq]
  simp_rw [h]
theorem ball_unconditional (n : ℕ) (r : ℝ) : UnconditionalBody (ball n r) := by
  intro x y h
  simp only [ball, Metric.mem_closedBall, dist_zero_right]
  rw [norm_eq_of_abs_eq h]
theorem cube_closed (n : ℕ) (r : ℝ) : IsClosed (cube n r) := by
  have heq : cube n r = ⋂ i : Fin n, {x : E n | |x i| ≤ r} := by
    ext x; simp [cube]
  rw [heq]
  exact isClosed_iInter fun i =>
    isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).abs continuous_const
theorem cube_bounded (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : Bornology.IsBounded (cube n r) := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : E n)).2
  refine ⟨Real.sqrt ((n : ℝ)*r^2), ?_⟩
  intro x hx
  have hxi : ∀ i, |x i| ≤ r := hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin n, r^2 := by
      exact Finset.sum_le_sum (fun i _ => by
        rw [Real.norm_eq_abs]
        nlinarith [hxi i, abs_nonneg (x i)])
    _ = _ := by simp
theorem cube_convex (n : ℕ) (r : ℝ) : Convex ℝ (cube n r) := by
  intro x hx y hy a b ha hb hab i
  have hxi : |x i| ≤ r := hx i
  have hyi : |y i| ≤ r := hy i
  change |a * x i + b * y i| ≤ r
  calc
    _ ≤ |a*x i| + |b*y i| := abs_add_le _ _
    _ = a*|x i| + b*|y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hxi ha) (mul_le_mul_of_nonneg_left hyi hb)
    _ = r := by rw [←add_mul,hab,one_mul]
theorem cube_originInterior (n : ℕ) {r : ℝ} (hr : 0 < r) : (0 : E n) ∈ interior (cube n r) := by
  have hsub : Metric.ball (0 : E n) r ⊆ cube n r := by
    intro x hx i
    have hnorm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hi : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) x i
    exact hi.trans hnorm.le
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hr)
theorem symmetric_of_unconditional {n : ℕ} {A : Set (E n)} (hA : UnconditionalBody A) :
    ∀ x ∈ A, -x ∈ A := by
  intro x hx
  exact (hA x (-x) (by intro i; change |x i| = |-x i|; simp)).mp hx
theorem cube_body (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsSymmetricConvexBody (cube n r) ∧ UnconditionalBody (cube n r) := by
  have hu := cube_unconditional n r
  exact ⟨⟨Metric.isCompact_of_isClosed_isBounded (cube_closed n r) (cube_bounded n hr.le),
      cube_convex n r, cube_originInterior n hr, symmetric_of_unconditional hu⟩, hu⟩
theorem ball_body (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsSymmetricConvexBody (ball n r) ∧ UnconditionalBody (ball n r) := by
  have hu := ball_unconditional n r
  refine ⟨⟨?_, ?_, ?_, symmetric_of_unconditional hu⟩, hu⟩
  · exact isCompact_closedBall _ _
  · exact convex_closedBall _ _
  · exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)
end KPZ
