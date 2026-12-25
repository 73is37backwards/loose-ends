module

public import problems.steinerberger_distance_variance.lean.HighDimGeometryBridge
public import problems.steinerberger_distance_variance.lean.GeneralHeight
public import problems.steinerberger_distance_variance.lean.AnnulusMoments
public import problems.steinerberger_distance_variance.lean.VolumeScaling
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimPolar
open MeasureTheory MeasureTheory.Measure Metric Set ProbabilityTheory Module
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1
def sphereLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : Measure (Sphere E) :=
  (((volume : Measure E).toSphere) univ)⁻¹ • (volume : Measure E).toSphere
def rawRadius (d : ℕ) (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc a b)).withDensity (fun r ↦ ENNReal.ofReal (r^(d-1)))
def radialLaw (d : ℕ) (a b : ℝ) : Measure ℝ :=
  (rawRadius d a b univ)⁻¹ • rawRadius d a b

def reconstruct (p : Sphere E × ℝ) : E := p.2 • (p.1:E)
def reconstructPos (p : Sphere E × Ioi (0:ℝ)) : E := (p.2:ℝ) • (p.1:E)

omit [Nontrivial E] in
lemma reconstruct_measurable : Measurable (@reconstruct E _ _) := by
  unfold reconstruct; fun_prop

omit [Nontrivial E] in
lemma reconstructPos_measurable : Measurable (@reconstructPos E _ _) := by
  unfold reconstructPos; fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma reconstructPos_norm (p : Sphere E × Ioi (0:ℝ)) : ‖reconstructPos p‖ = (p.2:ℝ) := by
  unfold reconstructPos
  rw [norm_smul,Real.norm_of_nonneg p.2.property.le]
  simp

/-- Polar reconstruction maps the actual product Haar decomposition to ambient volume. -/
theorem polar_map_volume :
    ( (volume : Measure E).toSphere.prod (volumeIoiPow (finrank ℝ E-1))).map reconstructPos
      = volume := by
  let e := homeomorphUnitSphereProd E
  let m := (volume : Measure E).comap (Subtype.val : ({0}ᶜ :Set E)→E)
  have he : m.map e = (volume : Measure E).toSphere.prod (volumeIoiPow (finrank ℝ E-1)) :=
    (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)).map_eq
  rw [← he, Measure.map_map reconstructPos_measurable e.measurable]
  have hcomp : reconstructPos ∘ e = (Subtype.val : ({0}ᶜ :Set E)→E) := by
    funext x
    calc
      _ = ((e.symm (e x) : ({0}ᶜ :Set E)):E) := by simp only [Function.comp_apply,reconstructPos,e,homeomorphUnitSphereProd_symm_apply_coe]
      _ = _ := congrArg Subtype.val (e.symm_apply_apply x)
  rw [hcomp,show m = (volume : Measure E).comap (Subtype.val : ({0}ᶜ :Set E)→E) from rfl,
    map_comap_subtype_coe (measurableSet_singleton _).compl, restrict_compl_singleton]

/-- Passing from positive-radii subtype to ordinary real radii, with no atom at zero. -/
theorem radial_raw_map (d : ℕ) {a b : ℝ} (ha : 0≤a) :
    ((volumeIoiPow (d-1)).restrict
      ((Subtype.val : Ioi (0:ℝ)→ℝ) ⁻¹' Icc a b)).map Subtype.val = rawRadius d a b := by
  let v : Ioi (0:ℝ)→ℝ := Subtype.val
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
      Measure.restrict_apply (measurable_subtype_coe hs)]
  change (volumeIoiPow (d-1)) (v ⁻¹' s ∩ v ⁻¹' Icc a b) = rawRadius d a b s
  rw [← preimage_inter, volumeIoiPow, withDensity_apply _ (measurable_subtype_coe (hs.inter measurableSet_Icc)),
    setLIntegral_subtype measurableSet_Ioi _ (fun r:ℝ ↦ ENNReal.ofReal (r^(d-1))),
    rawRadius, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hset : v '' (v ⁻¹' (s ∩ Icc a b)) = Ioi (0:ℝ) ∩ (s∩Icc a b) := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
  rw [hset]
  have H : Ioi (0:ℝ) ∩ (s∩Icc a b) =ᵐ[(volume : Measure ℝ)] s∩Ioc a b := by
    filter_upwards [(Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := a) (b := b)).symm] with x hx
    change (0<x ∧ x∈s ∧ x∈Icc a b) ↔ x∈s ∧ x∈Ioc a b
    constructor
    · rintro ⟨_,hsx,hx'⟩; exact ⟨hsx,hx.mp hx'⟩
    · rintro ⟨hsx,hx'⟩; exact ⟨ha.trans_lt hx'.1,hsx,hx.mpr hx'⟩
  rw [Measure.restrict_congr_set H,inter_comm s (Ioc a b)]

/-- Unnormalized polar product for the finite shell, using ordinary real radii. -/
theorem polar_map_band {a b : ℝ} (ha : 0≤a) :
    ((volume : Measure E).toSphere.prod (rawRadius (finrank ℝ E) a b)).map reconstruct
      = volume.restrict (DistanceVariance.AnnulusMoments.band (E:=E) a b) := by
  let σ := (volume : Measure E).toSphere
  let ν := volumeIoiPow (finrank ℝ E-1)
  let v : Ioi (0:ℝ)→ℝ := Subtype.val
  let T := v ⁻¹' Icc a b
  let S := DistanceVariance.AnnulusMoments.band (E:=E) a b
  have hraw : (ν.restrict T).map v = rawRadius (finrank ℝ E) a b :=
    radial_raw_map _ ha
  change (σ.prod (rawRadius _ a b)).map reconstruct = volume.restrict S
  rw [←hraw, ← (show σ.map id = σ from Measure.map_id), Measure.map_prod_map σ _ measurable_id measurable_subtype_coe,
    Measure.map_map reconstruct_measurable (measurable_id.prodMap measurable_subtype_coe)]
  have he : reconstruct ∘ Prod.map id v = (@reconstructPos E _ _) := by rfl
  rw [he]
  have hT : (reconstructPos : Sphere E × Ioi (0:ℝ)→E) ⁻¹' S = univ ×ˢ T := by
    ext x; change (a≤‖reconstructPos x‖ ∧ ‖reconstructPos x‖≤b) ↔ _
    rw [reconstructPos_norm]
    simp [T,v]
  have hf : σ.prod (ν.restrict T) = (σ.prod ν).restrict (univ ×ˢ T) := by
    nth_rw 1 [←Measure.restrict_univ (μ:=σ)]
    exact Measure.prod_restrict _ _
  rw [hf,←hT,←Measure.restrict_map reconstructPos_measurable (DistanceVariance.AnnulusMoments.band_closed a b).measurableSet,
    polar_map_volume]

theorem rawRadius_mass {d : ℕ} (hd : 0<d) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    rawRadius d a b univ = ENNReal.ofReal ((b^d-a^d)/(d:ℝ)) := by
  rw [rawRadius,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow (μ:=volume) (a:=a) (b:=b) (d-1)).1]
  · rw [← intervalIntegral.integral_of_le hab,integral_pow]
    have hN : ((d-1:ℕ):ℝ)+1=(d:ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
    rw [Nat.sub_add_cancel hd,hN]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    exact pow_nonneg (ha.trans hr.1.le) _

#print axioms polar_map_volume
#print axioms radial_raw_map
#print axioms polar_map_band
#print axioms rawRadius_mass
/-- The probability radial law has density d r^{d-1} if the difference of the
d-th powers of the radii is one. -/
theorem radialLaw_eq_density {d : ℕ} (hd : 0<d) {a b : ℝ} (ha : 0≤a) (hab : a≤b)
    (hpow : b^d-a^d=1) :
    radialLaw d a b = (volume.restrict (Ioc a b)).withDensity
      (fun r ↦ ENNReal.ofReal ((d:ℝ)*r^(d-1))) := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  rw [radialLaw,rawRadius_mass hd ha hab,hpow,
    show (ENNReal.ofReal (1/(d:ℝ)))⁻¹ = ENNReal.ofReal (d:ℝ) by
      rw [one_div,ENNReal.ofReal_inv_of_pos hd',inv_inv],
    rawRadius,←withDensity_smul _ (by fun_prop)]
  congr 1
  funext r
  exact (ENNReal.ofReal_mul hd'.le).symm

instance sphereLaw_prob : IsProbabilityMeasure (sphereLaw E) := by
  let σ := (volume : Measure E).toSphere
  have hσ : σ univ ≠ 0 := by
    exact fun h ↦ Measure.toSphere_ne_zero (volume : Measure E) (measure_univ_eq_zero.mp h)
  refine ⟨?_⟩
  rw [sphereLaw,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hσ (measure_ne_top _ _)]

instance rawRadius_sfinite (d : ℕ) (a b : ℝ) : SFinite (rawRadius d a b) := by
  unfold rawRadius; infer_instance

instance radialLaw_sfinite (d : ℕ) (a b : ℝ) : SFinite (radialLaw d a b) := by
  unfold radialLaw; infer_instance

theorem radialLaw_prob {d : ℕ} (hd : 0<d) {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    IsProbabilityMeasure (radialLaw d a b) := by
  have hmass := rawRadius_mass hd ha hab.le
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hpos : (0:ℝ)<(b^d-a^d)/(d:ℝ) :=
    div_pos (sub_pos.mpr (pow_lt_pow_left₀ hab ha hd.ne')) hd'
  have hn : rawRadius d a b univ ≠ 0 := by rw [hmass]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hf : rawRadius d a b univ ≠ ⊤ := by rw [hmass]; exact ENNReal.ofReal_ne_top
  exact ⟨by rw [radialLaw,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hn hf]⟩

/-- Independent uniform direction and the radius law reconstruct the uniform
probability on the actual shell. Includes a=0, because ambient volume has no atom at zero. -/
theorem polar_band_probability {a b : ℝ} (ha : 0≤a) (_hab : a<b) :
    MeasurePreserving (reconstruct : Sphere E×ℝ→E)
      ((sphereLaw E).prod (radialLaw (finrank ℝ E) a b))
      (cond volume (DistanceVariance.AnnulusMoments.band (E:=E) a b)) := by
  let σ := (volume : Measure E).toSphere
  let ρ := rawRadius (finrank ℝ E) a b
  let S := DistanceVariance.AnnulusMoments.band (E:=E) a b
  have hh : (σ.prod ρ).map reconstruct = (volume : Measure E).restrict S := polar_map_band ha
  have H := congrArg (fun m : Measure E ↦ m univ) hh
  rw [Measure.map_apply reconstruct_measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,←univ_prod_univ,Measure.prod_prod] at H
  have hσ : σ univ ≠ 0 := fun h ↦ Measure.toSphere_ne_zero (volume : Measure E) (measure_univ_eq_zero.mp h)
  refine ⟨reconstruct_measurable,?_⟩
  change (((σ univ)⁻¹ • σ).prod ((ρ univ)⁻¹ • ρ)).map reconstruct =
    ((volume : Measure E) S)⁻¹ • volume.restrict S
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    Measure.map_smul _ reconstruct_measurable.aemeasurable,hh,←H,
    ENNReal.mul_inv (.inl hσ) (.inl (measure_ne_top σ univ))]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Squared Euclidean chord formula for any two signed radial parameters. -/
theorem reconstruct_distance (p q : Sphere E × ℝ) :
    dist (reconstruct p) (reconstruct q) =
      Real.sqrt (p.2^2+q.2^2-2*p.2*q.2*⟪(p.1:E),(q.1:E)⟫_ℝ) := by
  have hp : ‖(p.1:E)‖=1 := mem_sphere_zero_iff_norm.mp p.1.property
  have hq : ‖(q.1:E)‖=1 := mem_sphere_zero_iff_norm.mp q.1.property
  rw [dist_eq_norm,←Real.sqrt_sq (norm_nonneg (reconstruct p-reconstruct q))]
  congr 1
  rw [reconstruct,reconstruct,norm_sub_sq_real,norm_smul,norm_smul,hp,hq,
    real_inner_smul_left,real_inner_smul_right,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
  ring

/-- Two independent uniform points on a shell are represented by two independent
direction-radius pairs; this transfers the entire distance law rather than just moments. -/
theorem polar_distance_law {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    let S := DistanceVariance.AnnulusMoments.band (E:=E) a b
    let law := (sphereLaw E).prod (radialLaw (finrank ℝ E) a b)
    Measure.map (fun p : (Sphere E×ℝ)×(Sphere E×ℝ) ↦
      Real.sqrt (p.1.2^2+p.2.2^2-2*p.1.2*p.2.2*⟪(p.1.1:E),(p.2.1:E)⟫_ℝ)) (law.prod law)
      = Measure.map (fun p:E×E ↦ dist p.1 p.2) ((cond volume S).prod (cond volume S)) := by
  intro S law
  have H := (polar_band_probability (E:=E) ha hab).prod (polar_band_probability (E:=E) ha hab)
  rw [←H.map_eq,Measure.map_map (by fun_prop) H.measurable]
  congr 1
  funext p
  exact (reconstruct_distance p.1 p.2).symm

#print axioms radialLaw_eq_density
#print axioms polar_band_probability
#print axioms polar_distance_law

section Model
open HighDimRadius HighDimLaw HighDimExpectation HighDimPair HighDimGeometryBridge

/-- Uniform radial-position sampling on the unit-volume annulus. -/
theorem radial_point_measurePreserving (n : ℕ) (hd : finrank ℝ E=n+3) {L : ℝ} (hL : 0<L) :
    MeasurePreserving (radialPoint (E:=E) n L)
      ((radLaw L).prod (sphereLaw E))
      (cond volume (DistanceVariance.AnnulusMoments.band (inner (n+3) L) (outer (n+3) L))) := by
  let d := n+3
  have hd0 : 0<d := by dsimp [d]; omega
  let a := inner d L
  let b := outer d L
  have ha : 0≤a := (inner_pos d L).le
  have hab : a<b := inner_lt_outer hd0 hL
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hL
  have hr : MeasurePreserving (radius d L) (radLaw L) (radialLaw d a b) := by
    refine ⟨(radius_cont d L).measurable,?_⟩
    rw [radialLaw_eq_density hd0 ha hab.le (shell_volume_power hd0 hL)]
    exact (radiusLaw_eq_map hd0 hL).symm
  have hp := polar_band_probability (E:=E) ha hab
  rw [hd] at hp
  have hs := Measure.measurePreserving_swap (μ:=radLaw L) (ν:=sphereLaw E)
  have hc := (MeasurePreserving.id (sphereLaw E)).prod hr
  exact hp.comp (hc.comp hs)

/-- For independent uniform spherical directions, their inner product has the
actual normalized beta law. The conditioning uses the verified height law for
every fixed unit direction, not an independence assumption about coordinates. -/
theorem angular_pair_measurePreserving (n : ℕ) (hd : finrank ℝ E=n+3) :
    MeasurePreserving (dot : Sphere E×Sphere E → ℝ)
      ((sphereLaw E).prod (sphereLaw E)) (HighDimBeta.weightedLaw n) := by
  let σ := sphereLaw E
  let ν := HighDimBeta.weightedLaw n
  let _ : IsProbabilityMeasure σ := sphereLaw_prob
  have hm : Measurable (dot : Sphere E×Sphere E→ℝ) := dot_cont.measurable
  refine ⟨hm,?_⟩
  change (σ.prod σ).map dot = ν
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have he (x : Sphere E) : σ (Prod.mk x ⁻¹' (dot ⁻¹' s)) = ν s := by
    change σ ((fun y : Sphere E ↦ ⟪(x:E),(y:E)⟫_ℝ) ⁻¹' s)=ν s
    rw [← Measure.map_apply (by fun_prop) hs]
    have hx : ‖(x:E)‖=1 := mem_sphere_zero_iff_norm.mp x.property
    exact congrArg (fun m : Measure ℝ ↦ m s) (DistanceVariance.GeneralHeight.sphere_beta_law n hd x hx)
  simp_rw [he]
  simp

/-- Actual distance variance of the optimizable geometric annulus equals the
concrete scalar model whose expansion was proved, via full measure-preserving
transport and the spherical height law. -/
theorem actual_model_variance_eq (n : ℕ) (hd : finrank ℝ E=n+3) {L : ℝ} (hL : 0<L) :
    normalizedDistanceVariance (DistanceVariance.AnnulusMoments.band (E:=E) (inner (n+3) L) (outer (n+3) L)) =
      modelVariance n L := by
  let S := DistanceVariance.AnnulusMoments.band (E:=E) (inner (n+3) L) (outer (n+3) L)
  let σ := sphereLaw E
  let τ := radLaw L
  let β := HighDimBeta.weightedLaw n
  let M := (τ.prod τ).prod β
  let law := (τ.prod σ).prod (τ.prod σ)
  let k : (ℝ×ℝ)×ℝ→ℝ := fun p ↦ kernel (invD n) p.1 p.2
  let c := Real.sqrt 2 * outer (n+3) L
  let _ : IsProbabilityMeasure τ := rad_prob hL
  let _ : IsProbabilityMeasure σ := sphereLaw_prob
  let _ : IsProbabilityMeasure β := HighDimBeta.law_prob n
  let _ : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure ((τ.prod τ).prod β))
  have hkmeas : AEStronglyMeasurable k M := by dsimp [k,kernel,coord]; fun_prop
  have hLp : MemLp k 2 M := by
    apply MemLp.of_bound hkmeas 2
    have Hrad : ∀ᵐ p ∂M, 0≤p.1.1 ∧ p.1.1≤L ∧ 0≤p.1.2 ∧ p.1.2≤L :=
      (Measure.quasiMeasurePreserving_fst (μ:=τ.prod τ) (ν:=β)).tendsto_ae.eventually
        (rad_pair_support L hL)
    have Hang : ∀ᵐ p ∂M, |p.2|≤1 :=
      (Measure.quasiMeasurePreserving_snd (μ:=τ.prod τ) (ν:=β)).tendsto_ae.eventually
        (HighDimBeta.law_support n)
    filter_upwards [Hrad,Hang] with p hp hz
    have hh : 0 ≤ invD n := by unfold invD; positivity
    have ht := coord_le_one hp.1 hh
    have hu := coord_le_one hp.2.2.1 hh
    have hq0 := coord_pos p.1.2 (invD n)
    have hs : Real.sqrt (coord p.1.1 (invD n)*coord p.1.2 (invD n))≤1 :=
      Real.sqrt_le_one.mpr ((mul_le_mul_of_nonneg_right ht hq0.le).trans (by simpa using hu))
    have hz' : -1≤p.2 := (abs_le.mp hz).1
    have hprod := mul_le_mul_of_nonneg_left hz' (Real.sqrt_nonneg (coord p.1.1 (invD n)*coord p.1.2 (invD n)))
    rw [Real.norm_eq_abs]
    change |Real.sqrt ((coord p.1.1 (invD n)+coord p.1.2 (invD n))/2 -
      Real.sqrt (coord p.1.1 (invD n)*coord p.1.2 (invD n))*p.2)|≤2
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hp := radial_point_measurePreserving (E:=E) n hd hL
  have hv := (hp.prod hp).variance_fun_comp (f:=fun w:E×E ↦ dist w.1 w.2) (by fun_prop)
  change variance (fun p:(ℝ×Sphere E)×(ℝ×Sphere E) ↦
    dist (radialPoint n L p.1) (radialPoint n L p.2)) law = normalizedDistanceVariance S at hv
  have hcross := crossing τ σ
  have hang := (MeasurePreserving.id (τ.prod τ)).prod (angular_pair_measurePreserving (E:=E) n hd)
  have hh := hang.comp hcross
  have hv' := hh.variance_fun_comp (f:=fun p:(ℝ×ℝ)×ℝ ↦ c*k p)
    ((hkmeas.const_mul c).aemeasurable)
  have he : (fun p:(ℝ×Sphere E)×(ℝ×Sphere E) ↦
      dist (radialPoint n L p.1) (radialPoint n L p.2)) =
      (fun p ↦ c*k (((p.1.1,p.2.1),dot (p.1.2,p.2.2)))) := by
    funext p
    rw [dist_eq_norm, distance_factor]
  rw [he] at hv
  change variance (fun p:(ℝ×Sphere E)×(ℝ×Sphere E) ↦ c*k (((p.1.1,p.2.1),dot (p.1.2,p.2.2)))) law
    = variance (fun p ↦ c*k p) M at hv'
  rw [←hv,hv',variance_const_mul,variance_eq_sub hLp]
  have hscale : c^2=volumeScale n L*2 := by
    unfold c
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    unfold outer volumeScale
    rw [←Real.exp_nat_mul]
    rw [mul_comm]
    congr 1
    congr 1
    unfold invD
    push_cast
    ring
  rw [hscale,modelVariance_eq_nested hL]
  have hI := integral_prod k (hLp.integrable one_le_two)
  have hI2 := integral_prod (fun p ↦ k p^2) hLp.integrable_sq
  change (volumeScale n L * 2) * ((∫ p,k p^2 ∂M)-(∫ p,k p ∂M)^2)=_
  rw [hI,hI2]

#print axioms radial_point_measurePreserving
#print axioms angular_pair_measurePreserving
#print axioms actual_model_variance_eq

end Model

end DistanceVariance.HighDimPolar

