module

public import problems.vasilyev_harmonic_hyperplanes.lean.Geometry

@[expose] public section

noncomputable section

namespace VasilyevReflection

def linearDelta {d : ℕ} (g : EuclideanIso d) : Point d →L[ℝ] Point d :=
  g.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap -
    ContinuousLinearMap.id ℝ (Point d)

theorem displacement_eq_linearDelta_add {d : ℕ} (g : EuclideanIso d) (x : Point d) :
    g x - x = linearDelta g x + g 0 := by
  have hh : g x = g.linearIsometryEquiv x + g 0 := by
    simpa using g.map_vadd (0 : Point d) x
  rw [hh]
  change g.linearIsometryEquiv x + g 0 - x = (g.linearIsometryEquiv x - x) + g 0
  abel

/-- Identity isolation in the standard operator norm plus translation norm topology.
In finite dimension this is exactly the usual Euclidean motion group topology. -/
def OperatorIdentityIsolated {d : ℕ} (G : Subgroup (EuclideanIso d)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ G, ‖linearDelta g‖ + ‖g 0‖ < ε → g = 1

/-- The compact-ball condition actually used in the classification is equivalent to the
ordinary topology on linear and translation coordinates. -/
theorem identityIsolated_iff_operator {d : ℕ} (G : Subgroup (EuclideanIso d)) :
    IdentityIsolated G ↔ OperatorIdentityIsolated G := by
  constructor
  · rintro ⟨R, ε, hR, hε, H⟩
    refine ⟨ε / (R + 1), by positivity, ?_⟩
    intro g hg hsmall
    apply H g hg
    intro x hx
    rw [dist_eq_norm, displacement_eq_linearDelta_add]
    have hnorm := (linearDelta g).le_opNorm x
    have hM : (‖linearDelta g‖ + ‖g 0‖) * (R + 1) < ε :=
      (lt_div_iff₀ (by positivity)).mp hsmall
    calc
      _ ≤ ‖linearDelta g x‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ ‖linearDelta g‖ * ‖x‖ + ‖g 0‖ := by linarith
      _ ≤ (‖linearDelta g‖ + ‖g 0‖) * (R + 1) := by
        have h1 := mul_le_mul_of_nonneg_left hx (norm_nonneg (linearDelta g))
        nlinarith [mul_nonneg (norm_nonneg (g 0)) hR.le, norm_nonneg (linearDelta g)]
      _ < ε := hM
  · rintro ⟨ε, hε, H⟩
    refine ⟨1, ε / 4, by norm_num, by positivity, ?_⟩
    intro g hg hsmall
    apply H g hg
    have hb : ‖g 0‖ < ε / 4 := by simpa using hsmall 0 (by simp)
    have hA : ‖linearDelta g‖ ≤ ε / 2 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro x hx
      have hh := hsmall x hx.le
      rw [dist_eq_norm] at hh
      have he : linearDelta g x = (g x - x) - g 0 := by
        rw [displacement_eq_linearDelta_add]
        abel
      rw [he]
      have h := norm_sub_le (g x - x) (g 0)
      linarith
    linarith

end VasilyevReflection
