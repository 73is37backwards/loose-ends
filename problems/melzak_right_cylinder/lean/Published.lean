module
public import problems.melzak_right_cylinder.lean.Simplex
public import problems.melzak_right_cylinder.lean.Frame
public import problems.melzak_right_cylinder.lean.MeasureBasic
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section

/-- Weakened form of Kannan--Lovász--Simonovits (1995), Theorem 4.1,
printed p.552: the unit ball is contained in every isotropic convex body.
Their normalization is exactly covariance I with no volume-one restriction. -/
def PublishedInball (n : ℕ) : Prop :=
  ∀ K : Set (E n), Body K → CenteredSecondMoment K 1 →
    Metric.closedBall 0 1 ⊆ K

/-- A standard one-dimensional marginal estimate for uniform convex-body
measures. By the marginal log-concavity theorem and the one-dimensional density
bound, the density of a mean-zero variance-a marginal is at most 1/√a.
This is the actual marginal density `area K u s / vol K` (unit normal u).
Lovász--Vempala, Geometry of logconcave functions and sampling algorithms,
Theorem 5.1 and Lemma 5.5(a); see also Brazitikos et al. (2026), §2.2, (2.6).
The displayed variance-a version is the rescaling of the unit-variance result. -/
def PublishedMarginalBound (n : ℕ) : Prop :=
  ∀ (K : Set (E n)) (a : ℝ), Body K → 0<a → CenteredSecondMoment K a →
    ∀ (u : E n) (s : ℝ), ‖u‖=1 → area K u s ≤ vol K / Real.sqrt a

theorem flat_simplex_body {n : ℕ} (hn : 0<n) (f : FlatFrame n) : Body (simplex f.ν) :=
  simplex_body hn f.ν f.norm_one f.sum_zero (by intro i j; simpa only [neg_div] using f.inner_eq i j) f.reconstruct

theorem flat_simplex_sections {n : ℕ} (hn : 2≤n) (P : PublishedMarginalBound n)
    (f : FlatFrame n) (hmom : CenteredSecondMoment (simplex f.ν) ((n:ℝ)/(n+2:ℝ))) :
    ∀ u s, ‖u‖=1 → area (simplex f.ν) u s ≤ 32*vol (simplex f.ν) := by
  have hn' : 0<n := by omega
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hK := flat_simplex_body hn' f
  have hpos : 0<(n:ℝ)/(n+2:ℝ) := by positivity
  have hsmall : (1:ℝ)/2 ≤ (n:ℝ)/(n+2:ℝ) := by
    apply (le_div_iff₀ (by positivity : 0<(n:ℝ)+2)).mpr
    linarith
  have hsqrt : (1:ℝ)/2 ≤ Real.sqrt ((n:ℝ)/(n+2:ℝ)) := by
    have hsq := Real.sq_sqrt hpos.le
    nlinarith [Real.sqrt_nonneg ((n:ℝ)/(n+2:ℝ))]
  intro u s hu
  exact (P _ _ hK hpos hmom u s hu).trans <| by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hpos)).mpr
    nlinarith [vol_nonneg (simplex f.ν), mul_nonneg (vol_nonneg (simplex f.ν)) (sub_nonneg.mpr hsqrt)]

end
end MelzakCylinder
