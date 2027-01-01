module

public import problems.kpz_busemann_petty_ovr.lean.Body
public import problems.kpz_busemann_petty_ovr.lean.Volume
public import problems.kpz_busemann_petty_ovr.lean.Glue

@[expose] public section

open scoped ENNReal InnerProductSpace
open Set MeasureTheory

namespace KPZ

abbrev dim (m : ℕ) : ℕ := 400*m^2

structure CubeCounterexample (m : ℕ) (a : ℝ) (f : E (dim m) → ℝ) : Prop where
  cubeBody : IsSymmetricConvexBody (cube (dim m) 1)
  cubeUnconditional : UnconditionalBody (cube (dim m) 1)
  ballBody : IsSymmetricConvexBody (ball (dim m) 3)
  ballUnconditional : UnconditionalBody (ball (dim m) 3)
  continuous : Continuous f
  nonnegative : ∀ x, 0 ≤ f x
  unconditional : Unconditional f
  even : ∀ x, f (-x) = f x
  supported : ∀ x ∉ cube (dim m) 1 ∪ ball (dim m) 3, f x = 0
  sections : ∀ u : E (dim m), ‖u‖ = 1 →
    sectionMass f (cube (dim m) 1) u ≤ sectionMass f (ball (dim m) 3) u
  cubeMassLower : ENNReal.ofReal (1/2) ≤ mass f (cube (dim m) 1)
  cubeMassUpper : mass f (cube (dim m) 1) ≤ 1
  ballMassPositive : 0 < mass f (ball (dim m) 3)
  ballMassUpper : mass f (ball (dim m) 3) ≤ ENNReal.ofReal (1/a)
  ratio : ENNReal.ofReal (a/2) * mass f (ball (dim m) 3) ≤ mass f (cube (dim m) 1)
  enclosing : cube (dim m) 1 ⊆ ball (dim m) (20*(m:ℝ))
  enclosingVolume : volume (ball (dim m) (20*(m:ℝ))) ≤
    ENNReal.ofReal ((3:ℝ)^(dim m)) * volume (cube (dim m) 1)
  enclosingBody : IsSymmetricConvexBody (ball (dim m) (20*(m:ℝ)))
  intersectionWitness : ∃ r : ℝ, 0 < r ∧
    ∀ u : E (dim m), ‖u‖ = 1 →
      volume (Subtype.val ⁻¹' ball (dim m) r : Set (plane u)) = ENNReal.ofReal (20*(m:ℝ)) ∧
      ∀ s : ℝ, 0 ≤ s → (s • u ∈ ball (dim m) (20*(m:ℝ)) ↔ s ≤ 20*(m:ℝ))

theorem mass_high_ge_half (m : ℕ) (hm : 0<m) :
    ENNReal.ofReal (1/2) ≤ mass (high (dim m)) (cube (dim m) 1) := by
  have hn : 0 < dim m := by unfold dim; positivity
  exact mass_high_ge_half_given_volumes hn
    (volume_cube _ (inner_cube_radius_nonneg hn)) (small_ball_volume m hm)

theorem mass_high_le_one (m : ℕ) :
    mass (high (dim m)) (cube (dim m) 1) ≤ 1 := by
  apply mass_high_le_one_given_volume
  rw [volume_cube _ (by norm_num : (0:ℝ) ≤ 1), mul_one]

theorem enclosing_cube (m : ℕ) :
    cube (dim m) 1 ⊆ ball (dim m) (20*(m:ℝ)) := by
  intro x hx
  have hxi : ∀ i, |x i| ≤ 1 := hx
  rw [ball, Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by positivity)]
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin (dim m), (1:ℝ)^2 := by
      exact Finset.sum_le_sum (fun i _ => by
        rw [Real.norm_eq_abs]
        nlinarith [hxi i, abs_nonneg (x i)])
    _ = _ := by simp [dim]; ring

theorem square_from_low (hs : BallCubeSlicing) (m : ℕ) (hm : 0<m)
    {h : E (dim m) → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) (hu : Unconditional h)
    (hK : ∀ x ∈ cube (dim m) 1, h x = 0) (hOutside : ∀ x ∉ ball (dim m) 3, h x = 0)
    (hL0 : 0 < mass h (ball (dim m) 3)) (hL1 : mass h (ball (dim m) 3) ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hSec : ∀ u : E (dim m), ‖u‖ = 1 →
      ENNReal.ofReal a ≤ sectionMass h (ball (dim m) 3) u) :
    ∃ f : E (dim m) → ℝ, CubeCounterexample m a f := by
  have hn : 2 ≤ dim m := by
    have hm' : 1 ≤ m := hm
    have : 1 ≤ m^2 := Nat.pow_pos hm
    unfold dim
    omega
  obtain ⟨f, hfc, hf0, hfu, hfe, hfs, hsec, hfK0, hfK1, hfL0, hfL1, hratio⟩ :=
    glue hn hs (mass_high_ge_half m hm) (mass_high_le_one m)
      hc h0 hu hK hOutside hL0 hL1 ha hSec
  refine ⟨f, (cube_body _ (by norm_num)).1, (cube_body _ (by norm_num)).2,
    (ball_body _ (by norm_num)).1, (ball_body _ (by norm_num)).2,
    hfc, hf0, hfu, hfe, hfs, hsec, hfK0, hfK1, hfL0, hfL1, hratio,
    enclosing_cube m, ?_, (ball_body _ (by positivity)).1, ?_⟩
  · rw [volume_cube _ (by norm_num : (0:ℝ) ≤ 1), mul_one,
      ← ENNReal.ofReal_mul (by positivity)]
    exact enclosing_ball_volume m hm
  · obtain ⟨r, hr, hR⟩ := ball_section_radius hn (show 0 < 20*(m:ℝ) by positivity)
    refine ⟨r, hr, fun u hu1 => ⟨hR u hu1, ?_⟩⟩
    intro s hsp
    rw [ball, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsp,
      hu1, mul_one]

end KPZ
