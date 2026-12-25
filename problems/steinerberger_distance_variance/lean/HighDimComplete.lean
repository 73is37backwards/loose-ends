module

public import problems.steinerberger_distance_variance.lean.HighDimActual
public import problems.steinerberger_distance_variance.lean.HighDimFinal
public import problems.steinerberger_distance_variance.lean.HighDimPolar
public import problems.steinerberger_distance_variance.lean.BetaKernel

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimComplete
open Set MeasureTheory ProbabilityTheory Metric DistanceVariance.AnnulusMoments HighDimActual HighDimRadius HighDimFinal HighDimExpectation Filter
open scoped ENNReal Topology
abbrev E (n:ℕ) := EuclideanSpace ℝ (Fin (n+3))
def domain (n:ℕ) (L:ℝ) : Set (E n) := band (HighDimRadius.inner (n+3) L) (outer (n+3) L)
def V (n:ℕ) (L:ℝ) : ℝ := normalizedDistanceVariance (domain n L)
lemma dim (n:ℕ) : Module.finrank ℝ (E n)=n+3 := by simp [E]

def direction (n:ℕ) : E n :=
  let x : E n := Classical.choose (exists_ne (0:E n))
  ‖x‖⁻¹ • x
lemma direction_unit (n:ℕ) : ‖direction n‖=1 := norm_smul_inv_norm (𝕜:=ℝ) (Classical.choose_spec (exists_ne (0:E n)))

theorem profile_volume (n:ℕ) {L:ℝ} (hL:0<L) :
    volume (domain n L)=volume (ball (0:E n) 1) :=
  parameter_band_mass (by omega) (dim n) hL

theorem profile_variance_model (n:ℕ) {L:ℝ} (hL:0<L) : V n L=modelVariance n L :=
  HighDimPolar.actual_model_variance_eq n (dim n) hL

theorem profile_coerce (n:ℕ) {L:ℝ} (hL:0<L) :
    (2-(chord n)^2)*(HighDimRadius.inner (n+3) L)^2 ≤ V n L := by
  have H := cond_band_lower (inner_pos (n+3) L).le (inner_lt_outer (by omega) hL)
    (direction n) (direction_unit n)
    (spherical_concavity_all (n+3) (by omega))
  rw [sphereChord_beta n (dim n) (direction n) (direction_unit n)] at H
  exact H

/-- Unconditional moving-optimizer limit, including the second-order value.
The hypothesis is precisely eventual global optimality over all equal-volume
Lebesgue measurable sets, rather than a stationary radius or a chosen profile. -/
theorem geometric_optimal_profiles {x:ℕ→ℝ} (hx:∀ᶠ n in atTop, 0<x n)
    (hmin:∀ᶠ n in atTop, IsLebesgueMinimizer (domain n (x n))) :
    ∃! p:ℝ, 0<p ∧ p=3*Real.tanh (p/2) ∧ Tendsto x atTop (𝓝 p) ∧
      Tendsto (fun n:ℕ => ((n:ℝ)+3)^2*(V n (x n)-invD n/2))
        atTop (𝓝 (7/16+DistanceVariance.HighDimProfile.profile p)) := by
  obtain ⟨p,hp,huniq⟩ := DistanceVariance.HighDimProfile.positive_root_unique
  have H := HighDimFinal.actual_optimizer_limit (x:=x)
    (m:=fun n => (HighDimRadius.inner (n+3) (x n))^2) (V:=V) (k:=chord)
    hp.1 hp.2 hx (Filter.Eventually.of_forall fun _=>le_rfl)
    (fun n L hL=>profile_variance_model n hL) (fun _=>rfl) ?_ ?_
  · exact ⟨p,⟨hp.1,hp.2,H.1,H.2⟩,fun q hq=>huniq q ⟨hq.1,hq.2.1⟩⟩
  · filter_upwards [hx,hmin] with n hn hm
    exact minimizing_parameter (by omega) (dim n) hn hm hp.1
  · filter_upwards [hx] with n hn
    exact profile_coerce n hn

theorem parameter_log_ratio (n:ℕ) (L:ℝ) :
    -( (n:ℝ)+3) * Real.log (HighDimRadius.inner (n+3) L / outer (n+3) L) = L := by
  have he : HighDimRadius.inner (n+3) L / outer (n+3) L =
      Real.exp (-L/((n:ℝ)+3)) := by
    unfold HighDimRadius.inner HighDimRadius.radius
    push_cast
    field_simp [outer_pos (n+3) L |>.ne']
  rw [he,Real.log_exp]
  field_simp

/-- An equal-volume annular minimizer has a positive logarithmic profile
given by its ordinary radius ratio, not by an independent model parameter. -/
theorem geometric_radius_parameter (n:ℕ) {a b:ℝ} (ha:0<a) (hab:a<b)
    (hv:volume (band (E:=E n) a b)=volume (ball (0:E n) 1)) :
    ∃ L>0, L= -((n:ℝ)+3)*Real.log (a/b) ∧ domain n L=band a b := by
  obtain ⟨L,hL,hA,hB⟩ := equal_ball_parameters ha hab hv
  rw [dim n] at hA hB
  refine ⟨L,hL,?_,?_⟩
  · rw [←hA,←hB,parameter_log_ratio]
  · unfold domain; rw [hA,hB]

/-- The asserted limits hold for every sequence of ordinary optimizing radius
pairs, including any selection among nonunique minimizers in each dimension. -/
theorem geometric_optimal_radii {a b:ℕ→ℝ}
    (hopt:∀ᶠ n in atTop, 0<a n ∧ a n<b n ∧
      volume (band (E:=E n) (a n) (b n))=volume (ball (0:E n) 1) ∧
      IsLebesgueMinimizer (band (E:=E n) (a n) (b n))) :
    ∃! p:ℝ, 0<p ∧ p=3*Real.tanh (p/2) ∧
      Tendsto (fun n:ℕ=> -((n:ℝ)+3)*Real.log (a n/b n)) atTop (𝓝 p) ∧
      Tendsto (fun n:ℕ=>((n:ℝ)+3)^2*(normalizedDistanceVariance (band (E:=E n) (a n) (b n))-invD n/2))
        atTop (𝓝 (7/16+DistanceVariance.HighDimProfile.profile p)) := by
  let x (n:ℕ) := -((n:ℝ)+3)*Real.log (a n/b n)
  have he : ∀ᶠ n in atTop, 0<x n ∧ domain n (x n)=band (E:=E n) (a n) (b n) := by
    filter_upwards [hopt] with n hn
    obtain ⟨L,hL,hx,hdom⟩ := geometric_radius_parameter n hn.1 hn.2.1 hn.2.2.1
    change L=x n at hx
    rw [←hx]
    exact ⟨hL,hdom⟩
  have H := geometric_optimal_profiles (x:=x) (he.mono fun _ h=>h.1) (by
    filter_upwards [he,hopt] with n he hn
    rw [he.2]; exact hn.2.2.2)
  obtain ⟨p,hp,huniq⟩ := H
  use p
  refine ⟨⟨hp.1,hp.2.1,hp.2.2.1,?_⟩,?_⟩
  · apply hp.2.2.2.congr'
    filter_upwards [he] with n hn
    unfold V
    rw [hn.2]
  · intro q hq
    apply huniq q
    refine ⟨hq.1,hq.2.1,hq.2.2.1,?_⟩
    apply hq.2.2.2.congr'
    filter_upwards [he] with n hn
    unfold V
    rw [hn.2]

end DistanceVariance.HighDimComplete
#print axioms DistanceVariance.HighDimComplete.geometric_optimal_profiles

#print axioms DistanceVariance.HighDimComplete.geometric_radius_parameter

#print axioms DistanceVariance.HighDimComplete.geometric_optimal_radii
