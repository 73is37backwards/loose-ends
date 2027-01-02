module
public import problems.melzak_right_cylinder.lean.MeasureBasic
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic
@[expose] public section

namespace MelzakCylinder
open Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Pointwise ENNReal
noncomputable section

variable {n : ℕ}

/-- The change of variables law for the literal affine image of a compact set. -/
theorem affine_integral {K : Set (E n)} (hK : IsCompact K) (T : E n ≃ₗ[ℝ] E n)
    (c : E n) (f : E n → ℝ) :
    ∫ x in affineImage K T c, f x =
      |LinearMap.det (T : E n →ₗ[ℝ] E n)| * ∫ x in K, f (c+T x) := by
  have hd : ∀ x ∈ K, HasFDerivWithinAt (fun x : E n => c+T x)
      T.toContinuousLinearEquiv.toContinuousLinearMap K x := by
    intro x _
    exact ((T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).const_add c).hasFDerivWithinAt
  have hi : Set.InjOn (fun x : E n => c+T x) K := fun _ _ _ _ h => T.injective (add_left_cancel h)
  unfold affineImage
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet hd hi]
  change (∫ x in K, ‖(LinearMap.det (T : E n →ₗ[ℝ] E n))‖ • f (c+T x)) = _
  simp [Real.norm_eq_abs,smul_eq_mul,integral_const_mul]

/-- The centroid of the compact body (defined using actual Lebesgue integral). -/
def centroid (K : Set (E n)) : E n := (vol K)⁻¹ • ∫ x in K, x

def centered (K : Set (E n)) : Set (E n) :=
  affineImage K (LinearEquiv.refl ℝ (E n)) (-centroid K)

theorem centered_body {K : Set (E n)} (hK : Body K) : Body (centered K) :=
  affine_body hK _ _

theorem centered_first {K : Set (E n)} (hK : Body K) (u : E n) :
    ∫ x in centered K, inner ℝ u x = 0 := by
  unfold centered
  rw [affine_integral hK.1]
  simp only [LinearEquiv.refl_apply, LinearEquiv.refl_toLinearMap, LinearMap.det_id, abs_one, one_mul]
  let _ : IsFiniteMeasure ((volume : Measure (E n)).restrict K) := isFiniteMeasure_restrict.mpr hK.1.measure_ne_top
  have hi : IntegrableOn (fun x : E n => x) K volume := continuous_id.continuousOn.integrableOn_compact hK.1
  have hf : IntegrableOn (fun x : E n => inner ℝ u x) K volume := hi.const_inner u
  simp_rw [inner_add_right,integral_add (integrable_const _) hf, setIntegral_const, smul_eq_mul,
    integral_inner hi]
  have hV : 0 < vol K := vol_pos hK
  unfold centroid vol
  rw [inner_neg_right,real_inner_smul_right]
  change (vol K) * -((vol K)⁻¹ * inner ℝ u (∫ x in K, x)) + _ = 0
  field_simp [hV.ne']; ring

/-- The normalized (uncentered) covariance operator on a compact set. We use
this only after subtracting the centroid. -/
def covariance (K : Set (E n)) : E n →ₗ[ℝ] E n :=
  (vol K)⁻¹ • (covarianceOperator ((volume : Measure (E n)).restrict K)).toLinearMap

theorem compact_memLp_id {K : Set (E n)} (hK : IsCompact K) :
    MemLp (id : E n → E n) 2 ((volume : Measure (E n)).restrict K) := by
  let _ : IsFiniteMeasure ((volume : Measure (E n)).restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  obtain ⟨C,hC⟩ := hK.bddAbove_image (f := fun x => ‖x‖) continuous_norm.continuousOn
  refine MemLp.of_bound aestronglyMeasurable_id C ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hC ⟨x,hx,rfl⟩

theorem covariance_inner {K : Set (E n)} (hK : IsCompact K) (u v : E n) :
    inner ℝ (covariance K u) v = (vol K)⁻¹ * ∫ x in K, inner ℝ u x * inner ℝ v x := by
  unfold covariance
  rw [LinearMap.smul_apply,real_inner_smul_left]
  exact congrArg ((vol K)⁻¹ * ·) (covarianceOperator_inner (compact_memLp_id hK) u v)

theorem covariance_symmetric {K : Set (E n)} (hK : IsCompact K) : (covariance K).IsSymmetric := by
  intro u v
  rw [← real_inner_comm u (covariance K v), covariance_inner hK, covariance_inner hK]
  congr 1
  simp_rw [mul_comm (inner ℝ u _)]

/-- A nonzero linear functional cannot vanish on a set with interior. -/
theorem nonzero_inner_interior {K : Set (E n)} (hK : (interior K).Nonempty)
    {u : E n} (hu : u≠0) : ∃ x ∈ interior K, inner ℝ u x ≠ 0 := by
  obtain ⟨x,hx⟩ := hK
  by_cases hh : inner ℝ u x = 0
  · obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    let t := r/(2*‖u‖)
    have ht : 0<t := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hu))
    refine ⟨x+t • u, hball ?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      dsimp [t]
      have hn : 0<‖u‖ := norm_pos_iff.mpr hu
      rw [show r/(2*‖u‖)*‖u‖=r/2 by field_simp [hn.ne']]
      linarith
    · rw [inner_add_right,hh,real_inner_smul_right,real_inner_self_eq_norm_sq,zero_add]
      positivity
  · exact ⟨x,hx,hh⟩

theorem covariance_positive {K : Set (E n)} (hK : Body K) {u : E n} (hu : u≠0) :
    0 < inner ℝ (covariance K u) u := by
  rw [covariance_inner hK.1]
  apply mul_pos (inv_pos.mpr (vol_pos hK))
  let f : E n → ℝ := fun x => (inner ℝ u x)^2
  have hc : Continuous f := by fun_prop
  have hi : IntegrableOn f K volume := hc.continuousOn.integrableOn_compact hK.1
  have hnon : 0 ≤ f := fun _ => sq_nonneg _
  have hpos : 0 < (volume : Measure (E n)).restrict K (Function.support f) := by
    obtain ⟨x,hx,hx'⟩ := nonzero_inner_interior hK.2.2 hu
    have hne : (Function.support f ∩ interior K).Nonempty := ⟨x, ⟨pow_ne_zero _ hx',hx⟩⟩
    have hop : IsOpen (Function.support f ∩ interior K) := hc.isOpen_support.inter isOpen_interior
    rw [Measure.restrict_apply hc.isOpen_support.measurableSet]
    exact (hop.measure_pos volume hne).trans_le (measure_mono (fun _ hz => ⟨hz.1, interior_subset hz.2⟩))
  have h := (integral_pos_iff_support_of_nonneg hnon hi).mpr hpos
  simpa [f,pow_two] using h

end
end MelzakCylinder
