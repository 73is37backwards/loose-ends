module

public import problems.steinerberger_distance_variance.lean.AngularProjection

@[expose] public section


noncomputable section
namespace DistanceVariance.ProjectionNormFactor
open Set MeasureTheory Metric Function AngularProjection
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- Angular average of an absolute scalar projection. -/
def absAvg (x : E) : ℝ := ∫ u : UnitSphere E, |⟪(u:E),x⟫| ∂(volume : Measure E).toSphere

theorem absAvg_radial : IsRadial (absAvg (E := E)) := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g
  ext x
  have H := (sphereIso_preserving g).integral_comp' (fun u : UnitSphere E => |⟪(u:E),g x⟫|)
  change (∫ u : UnitSphere E, |⟪g (u:E),g x⟫| ∂(volume : Measure E).toSphere) = _ at H
  simp_rw [g.inner_map_map] at H
  exact H.symm

theorem absAvg_formula (e : E) (he : ‖e‖=1) (x : E) :
    absAvg x = absAvg e*‖x‖ := by
  have H := absAvg_radial (a:=x) (b:=‖x‖ • e) (by simp [norm_smul,he])
  rw [H]
  simp_rw [absAvg,real_inner_smul_right,abs_mul,abs_norm,integral_const_mul,mul_comm ‖x‖]

theorem absAvg_pos (e : E) (he : ‖e‖=1) : 0 < absAvg e := by
  have hi : Integrable (fun u : UnitSphere E => |⟪(u:E),e⟫|) (volume : Measure E).toSphere := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    simpa [he] using abs_real_inner_le_norm (u:E) e
  apply (integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _) hi).mpr
  apply IsOpen.measure_pos _ (isOpen_ne_fun (by fun_prop) continuous_const)
  exact ⟨⟨e,by simpa [mem_sphere] using he⟩,by simp [he]⟩

/-- Fubini comparison of angular and radial absolute first moments. -/
theorem absolute_average {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (z : A → E) (hz : Measurable z) (hi : Integrable (fun a => ‖z a‖) μ)
    (e : E) (he : ‖e‖=1) (q : ℝ)
    (h : ∀ u : UnitSphere E, (∫ a, |⟪(u:E),z a⟫| ∂μ)=q) :
    absAvg e * (∫ a, ‖z a‖ ∂μ) = (volume : Measure E).toSphere.real univ*q := by
  let σ := (volume : Measure E).toSphere
  have H : Integrable (fun w : UnitSphere E × A => |⟪(w.1:E),z w.2⟫|) (σ.prod μ) := by
    refine (hi.comp_snd σ).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
    simpa using abs_real_inner_le_norm (w.1:E) (z w.2)
  have H' := integral_integral_swap (f:=fun u : UnitSphere E => fun a : A => |⟪(u:E),z a⟫|) H
  simp_rw [h,integral_const,smul_eq_mul] at H'
  change σ.real univ*q = ∫ a, absAvg (z a) ∂μ at H'
  have heq : (fun a => absAvg (z a)) = (fun a => absAvg e*‖z a‖) := funext fun a => absAvg_formula e he (z a)
  rw [heq,integral_const_mul] at H'
  exact H'.symm

section Split
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] [Nontrivial F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G]
    [BorelSpace G] [FiniteDimensional ℝ G]

def inl (x : F) : Split F G := WithLp.toLp 2 (x,0)

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ G] in
omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] in
lemma inl_norm (x : F) : ‖inl (G:=G) x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [inl]

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] in
lemma inl_inner (x : F) (z : Split F G) :
    ⟪inl (G:=G) x,z⟫ = ⟪x,z.fst⟫ := by
  simp [inl,WithLp.prod_inner_apply]

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ G] in
omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] in
lemma fst_norm_le (z : Split F G) : ‖z.fst‖ ≤ ‖z‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖z.snd‖])

def factor (e : F) : ℝ :=
  (absAvg (inl (G:=G) e) * (volume : Measure F).toSphere.real univ) /
    (absAvg e * (volume : Measure (Split F G)).toSphere.real univ)

theorem factor_pos (e : F) (he : ‖e‖=1) : 0 < factor (G:=G) e := by
  have : Nontrivial (Split F G) := ⟨⟨inl (G:=G) e,0,by
    intro h; have H := inl_norm (G:=G) e; rw [h,norm_zero,he] at H; norm_num at H⟩⟩
  have : NeZero ((volume : Measure F).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have : NeZero ((volume : Measure (Split F G)).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  exact div_pos (mul_pos (absAvg_pos _ (by rw [inl_norm,he])) measureReal_univ_pos)
    (mul_pos (absAvg_pos _ he) measureReal_univ_pos)

omit [Nontrivial F] in
/-- Every rotation-invariant vector law has the same ratio of projected/full
mean norms. The radiality hypothesis only concerns absolute linear first moments,
and is weaker than full invariance. -/
theorem projected_norm_factor {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (z : A → Split F G) (hz : Measurable z) (hi : Integrable (fun a => ‖z a‖) μ)
    (hr : IsRadial (fun x : Split F G => ∫ a, |⟪x,z a⟫| ∂μ))
    (e : F) (he : ‖e‖=1) :
    ∫ a, ‖(z a).fst‖ ∂μ = factor (G:=G) e * ∫ a, ‖z a‖ ∂μ := by
  let q := ∫ a, |⟪inl (G:=G) e,z a⟫| ∂μ
  have h1 (u : UnitSphere (Split F G)) :
      (∫ a, |⟪(u:Split F G),z a⟫| ∂μ)=q := by
    apply hr; change ‖(u:Split F G)‖=‖inl (G:=G) e‖; rw [inl_norm,he]; simp
  have H := absolute_average μ z hz hi (inl (G:=G) e) (by rw [inl_norm,he]) q h1
  have hf : Integrable (fun a => ‖(z a).fst‖) μ :=
    hi.mono' (by fun_prop) (ae_of_all _ fun a => by simpa using fst_norm_le (z a))
  have h2 (u : UnitSphere F) :
      (∫ a, |⟪(u:F),(z a).fst⟫| ∂μ)=q := by
    simp_rw [← inl_inner]
    apply hr; change ‖inl (G:=G) (u:F)‖=‖inl (G:=G) e‖; rw [inl_norm,inl_norm,he]; simp
  have H' := absolute_average μ _ ((WithLp.continuous_fst 2 F G).measurable.comp hz) hf e he q h2
  have : Nontrivial (Split F G) := ⟨⟨inl (G:=G) e,0,by
    intro h; have H := inl_norm (G:=G) e; rw [h,norm_zero,he] at H; norm_num at H⟩⟩
  have : NeZero ((volume : Measure (Split F G)).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hp := measureReal_univ_pos (μ := (volume : Measure (Split F G)).toSphere)
  have hp' := absAvg_pos e he
  change absAvg e * (∫ a, ‖(z a).fst‖ ∂μ) = _ at H'
  unfold factor
  field_simp [hp.ne',hp'.ne']
  linear_combination (volume : Measure (Split F G)).toSphere.real univ*H' -
    (volume : Measure F).toSphere.real univ*H

omit [Nontrivial F] in
/-- Evaluating the constant on the uniform full sphere yields exactly E U. -/
theorem factor_spherical_length (e : F) (he : ‖e‖=1) :
    factor (G:=G) e =
      (∫ u : UnitSphere (Split F G), ‖(u:Split F G).fst‖ ∂(volume : Measure (Split F G)).toSphere) /
      (volume : Measure (Split F G)).toSphere.real univ := by
  let σ := (volume : Measure (Split F G)).toSphere
  have hr : IsRadial (fun x : Split F G => ∫ u : UnitSphere (Split F G), |⟪x,(u:Split F G)⟫| ∂σ) := by
    have H : (fun x : Split F G => ∫ u : UnitSphere (Split F G), |⟪x,(u:Split F G)⟫| ∂σ) = absAvg := by
      funext x; unfold absAvg; apply integral_congr_ae (ae_of_all _ fun u => ?_); rw [real_inner_comm]
    rw [H]; exact absAvg_radial
  have hi : Integrable (fun u : UnitSphere (Split F G) => ‖(u:Split F G)‖) σ := by simp
  have H := projected_norm_factor σ (fun u : UnitSphere (Split F G) => (u:Split F G))
    measurable_subtype_coe hi hr e he
  simp only [mem_sphere_zero_iff_norm.mp (Subtype.property _),integral_const,smul_eq_mul,mul_one] at H
  have : Nontrivial (Split F G) := ⟨⟨inl (G:=G) e,0,by
    intro h; have H := inl_norm (G:=G) e; rw [h,norm_zero,he] at H; norm_num at H⟩⟩
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  rw [H]
  exact (mul_div_cancel_right₀ _ (measureReal_univ_pos (μ := σ)).ne').symm

end Split

#print axioms projected_norm_factor
#print axioms factor_spherical_length
end DistanceVariance.ProjectionNormFactor
