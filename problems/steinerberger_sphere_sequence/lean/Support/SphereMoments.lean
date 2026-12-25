module

public import problems.steinerberger_sphere_sequence.lean.Support.Height3
public import problems.steinerberger_sphere_sequence.lean.Support.HighDimBeta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace DistanceVariance.SphereMoments
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal Pointwise InnerProductSpace Real

abbrev Base (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Split (n : ℕ) := WithLp 2 (Base n × ℝ)

theorem split_dim (n : ℕ) : Module.finrank ℝ (Split n)=n+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (Base n × ℝ)).finrank_eq,Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]

def split (n : ℕ) : Base n × ℝ ≃ᵐ Split n := MeasurableEquiv.toLp 2 (Base n × ℝ)

lemma sq_split {n : ℕ} (y : Base n) (z : ℝ) : ‖split n (y,z)‖^2 = ‖y‖^2+z^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖y‖^2 + ‖z‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

/-- Fubini slicing of a ball by the last coordinate. -/
theorem ball_slice_power (n : ℕ) (hn : 0<n) (k : ℕ) :
    (∫ x in ball (0:Split n) 1, x.snd^(2*k)) =
      volume.real (ball (0:Base n) 1) * DistanceVariance.HighDimBeta.K n k := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let B : Set (Split n) := ball 0 1
  let C : Set (Base n × ℝ) := split n ⁻¹' B
  have hp : MeasurePreserving (split n) (volume : Measure (Base n × ℝ)) volume :=
    WithLp.volume_preserving_toLp (U:=Base n) (V:=ℝ)
  have HI := hp.setIntegral_preimage_emb (split n).measurableEmbedding (fun x : Split n ↦ x.snd^(2*k)) B
  change (∫ x in C, x.2^(2*k)) = ∫ x in B, x.snd^(2*k) at HI
  rw [← HI,← integral_indicator ((split n).measurable measurableSet_ball)]
  have i : IntegrableOn (fun x : Split n ↦ x.snd^(2*k)) B :=
    ((show Continuous (fun x : Split n ↦ x.snd^(2*k)) by fun_prop).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have i' : IntegrableOn (fun x : Base n × ℝ ↦ x.2^(2*k)) C volume :=
    (hp.integrableOn_comp_preimage (split n).measurableEmbedding).mpr i
  have i'' : Integrable (C.indicator (fun x : Base n × ℝ ↦ x.2^(2*k)))
      ((volume : Measure (Base n)).prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff ((split n).measurable measurableSet_ball)).mpr i'
  change (∫ x, C.indicator (fun x : Base n × ℝ ↦ x.2^(2*k)) x ∂((volume : Measure (Base n)).prod volume))=_
  rw [integral_prod_symm _ i'']
  have eq (z : ℝ) : (fun y : Base n ↦ C.indicator (fun x : Base n × ℝ ↦ x.2^(2*k)) (y,z)) =
      (ball (0:Base n) (Real.sqrt (1-z^2))).indicator (fun _ ↦ z^(2*k)) := by
    have H (y : Base n) : (y,z)∈C ↔ y∈ball (0:Base n) (Real.sqrt (1-z^2)) := by
      change split n (y,z) ∈ ball (0:Split n) 1 ↔ _
      rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,sq_split,mem_ball,dist_zero_right]
      constructor
      · intro h
        have hR : 0≤1-z^2 := by linarith [sq_nonneg ‖y‖]
        rw [← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt hR]
        linarith
      · intro h
        have hR := Real.sqrt_pos.mp ((norm_nonneg _).trans_lt h)
        have H' := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h
        rw [Real.sq_sqrt hR.le] at H'
        linarith
    funext y
    by_cases h : (y,z)∈C
    · simp [indicator_of_mem h,indicator_of_mem ((H y).mp h)]
    · simp [indicator_of_notMem h,indicator_of_notMem (fun hy ↦ h ((H y).mpr hy))]
  simp_rw [eq,integral_indicator measurableSet_ball,integral_const,measureReal_def,restrict_apply_univ,← measureReal_def,smul_eq_mul]
  have hSphere (z : ℝ) : volume.real (ball (0:Base n) (Real.sqrt (1-z^2))) =
      (Real.sqrt (1-z^2))^n * volume.real (ball (0:Base n) 1) := by
    by_cases h : Real.sqrt (1-z^2)=0
    · simp [h,hn.ne']
    · rw [measureReal_def,Measure.addHaar_ball_of_pos volume (0:Base n) (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)),finrank_euclideanSpace_fin,
        ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← measureReal_def]
  simp_rw [hSphere]
  have mulRe : (fun z : ℝ ↦ (Real.sqrt (1-z^2))^n * volume.real (ball (0:Base n) 1) * z^(2*k)) =
      fun z ↦ volume.real (ball (0:Base n) 1) * (z^(2*k)*(Real.sqrt (1-z^2))^n) := by funext z; ring
  rw [mulRe,integral_const_mul]
  congr 1
  have Heq : (fun z : ℝ ↦ z^(2*k)*(Real.sqrt (1-z^2))^n) =
      (Icc (-1:ℝ) 1).indicator (fun z => z^(2*k)*(Real.sqrt (1-z^2))^n) := by
    funext z
    by_cases h : z∈Icc (-1:ℝ) 1
    · rw [indicator_of_mem h]
    · have hR : 1-z^2≤0 := by
        by_contra! hR
        have hh := (sq_lt_sq₀ (abs_nonneg z) zero_le_one).mp (by rw [sq_abs]; linarith : |z|^2<1^2)
        exact h (abs_le.mp hh.le)
      rw [indicator_of_notMem h,Real.sqrt_eq_zero_of_nonpos hR,zero_pow hn.ne',mul_zero]
  rw [Heq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  rfl

section Polar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem polar_power (f : E →ₗ[ℝ] ℝ) (k : ℕ) :
    (∫ x in ball (0:E) 1, f x^k) =
      (∫ u : sphere (0:E) 1, f (u:E)^k ∂(volume : Measure E).toSphere) /
      ((Module.finrank ℝ E : ℝ)+k) := by
  let μ : Measure E := volume
  let g : E → ℝ := (ball (0:E) 1).indicator (fun x => f x^k)
  let d := Module.finrank ℝ E
  have hd : 0<d := Module.finrank_pos
  calc
    _ = ∫ x, g x ∂μ := by rw [← integral_indicator measurableSet_ball]
    _ = ∫ x : ({0}ᶜ : Set E), g x ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ x : sphere (0:E) 1 × Ioi (0:ℝ), g ((x.2:ℝ) • (x.1:E))
      ∂μ.toSphere.prod (Measure.volumeIoiPow (d-1)) := by
      have H := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) (fun x : sphere (0:E) 1 × Ioi (0:ℝ) =>
          g ((x.2:ℝ) • (x.1:E)))
      rw [← H]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      have hh := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x)
      simpa only [homeomorphUnitSphereProd_symm_apply_coe] using congrArg g hh.symm
    _ = (∫ u : sphere (0:E) 1, f (u:E)^k ∂μ.toSphere) *
      (∫ r : Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun t => t^k) (r:ℝ)
        ∂Measure.volumeIoiPow (d-1)) := by
      rw [← integral_prod_mul]
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      have H : ‖(z.2:ℝ) • (z.1:E)‖ = (z.2:ℝ) := by
        rw [norm_smul,Real.norm_of_nonneg z.2.property.le]; simp
      by_cases h : (z.2:ℝ)<1
      · have hb : (z.2:ℝ) • (z.1:E)∈ball (0:E) 1 := by rwa [mem_ball,dist_zero_right,H]
        have hr : (z.2:ℝ)∈Iio 1 := h
        rw [show g ((z.2:ℝ) • (z.1:E)) = f ((z.2:ℝ) • (z.1:E))^k by dsimp [g]; rw [indicator_of_mem hb],
          indicator_of_mem hr,map_smul,smul_eq_mul,mul_pow,mul_comm]
      · have hb : (z.2:ℝ) • (z.1:E)∉ball (0:E) 1 := by rwa [mem_ball,dist_zero_right,H]
        rw [show g ((z.2:ℝ) • (z.1:E))=0 by dsimp [g]; rw [indicator_of_notMem hb],indicator_of_notMem h,mul_zero]
    _ = _ := by
      have hR : (∫ r : Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun t => t^k) (r:ℝ)
        ∂Measure.volumeIoiPow (d-1)) = 1/((d:ℝ)+k) := by
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul]
        · rw [integral_subtype_comap measurableSet_Ioi (fun s : ℝ => (Real.toNNReal (s^(d-1))) • ((Iio (1:ℝ)).indicator (fun t => t^k) s))]
          have eq : Set.EqOn (fun s : ℝ => (Real.toNNReal (s^(d-1))) • ((Iio (1:ℝ)).indicator (fun t => t^k) s))
            ((Ioo 0 1).indicator (fun t : ℝ => t^(d-1+k))) (Ioi 0) := by
            intro s hs
            dsimp only
            by_cases h : s < 1
            · rw [indicator_of_mem (show s ∈ Iio (1:ℝ) from h),indicator_of_mem (show s ∈ Ioo (0:ℝ) 1 from ⟨hs,h⟩),
                NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (show 0 ≤ s from le_of_lt hs) _),smul_eq_mul,pow_add]
            · rw [indicator_of_notMem (show s ∉ Iio (1:ℝ) from h),
                indicator_of_notMem (show s ∉ Ioo (0:ℝ) 1 from fun hh => h hh.2),smul_zero]
          rw [setIntegral_congr_fun measurableSet_Ioi eq,setIntegral_indicator measurableSet_Ioo]
          rw [inter_eq_right.mpr (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from fun x hx => hx.1),
            Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_pow]
          have hk : d-1+k+1=d+k := by omega
          have hcast : (↑(d-1+k):ℝ)+1=(d:ℝ)+k := by exact_mod_cast hk
          rw [hk,hcast]
          rw [zero_pow (show d+k≠0 by omega)]; simp [one_div]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal
      rw [hR]
      simp [μ,d,div_eq_mul_inv]
end Polar


abbrev K := DistanceVariance.HighDimBeta.K

def heightLinear (n : ℕ) : Split n →ₗ[ℝ] ℝ where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sphere_split_power (n : ℕ) (hn : 0<n) (k : ℕ) :
    (∫ u : sphere (0:Split n) 1, (u:Split n).snd^(2*k) ∂(volume : Measure (Split n)).toSphere) =
      ((n:ℝ)+1+2*k)*volume.real (ball (0:Base n) 1)*K n k := by
  have H := polar_power (heightLinear n) (2*k)
  rw [split_dim] at H
  change (∫ x in ball (0:Split n) 1, x.snd^(2*k)) =
    (∫ u : sphere (0:Split n) 1, (u:Split n).snd^(2*k) ∂(volume : Measure (Split n)).toSphere) /
      (↑(n+1)+↑(2*k):ℝ) at H
  rw [ball_slice_power n hn k] at H
  have hD : ((↑(n+1)+↑(2*k)):ℝ)≠0 := by positivity
  have H' := (eq_div_iff hD).mp H
  rw [← H']
  push_cast; ring

theorem sphere_split_normalized (n : ℕ) (hn : 0<n) (k : ℕ) :
    (∫ u : sphere (0:Split n) 1, (u:Split n).snd^(2*k) ∂(volume : Measure (Split n)).toSphere) /
      (volume : Measure (Split n)).toSphere.real univ =
    (((n:ℝ)+1+2*k)/((n:ℝ)+1))*(K n k / K n 0) := by
  have H0 := sphere_split_power n hn 0
  simp only [pow_zero,integral_const,smul_eq_mul,mul_one,Nat.cast_zero,mul_zero,add_zero] at H0
  rw [sphere_split_power n hn k,H0]
  have hV : 0<volume.real (ball (0:Base n) 1) := ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hK := DistanceVariance.HighDimBeta.K_pos n
  field_simp [hV.ne',hK.ne']

theorem sphere_split_even_moments (n : ℕ) (hn : 0<n) :
    let M (k : ℕ) := (∫ u : sphere (0:Split n) 1, (u:Split n).snd^(2*k) ∂(volume : Measure (Split n)).toSphere) /
        (volume : Measure (Split n)).toSphere.real univ
    M 1=1/((n:ℝ)+1) ∧ M 2=3/(((n:ℝ)+1)*((n:ℝ)+3)) ∧ M 3=15/(((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)) := by
  dsimp only
  rw [sphere_split_normalized n hn 1,sphere_split_normalized n hn 2,sphere_split_normalized n hn 3]
  obtain ⟨h1,h2,h3⟩ := DistanceVariance.HighDimBeta.beta_moments n
  rw [h1,h2,h3]
  norm_num
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

section Generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

def axis (n : ℕ) : Split n := toLp 2 ((0:Base n),(1:ℝ))
lemma axis_norm (n : ℕ) : ‖axis n‖=1 := by rw [axis,WithLp.norm_toLp_snd]; norm_num
lemma axis_inner (n : ℕ) (x : Split n) : ⟪axis n,x⟫_ℝ = x.snd := by simp [axis,WithLp.prod_inner_apply]

def iso (n : ℕ) (hd : Module.finrank ℝ E = n+1) : E ≃ₗᵢ[ℝ] Split n :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr (hd.trans (split_dim n).symm))).repr.trans
    ((stdOrthonormalBasis ℝ (Split n)).repr.symm)

def orientedIso (n : ℕ) (hd : Module.finrank ℝ E=n+1) (e : E) : E ≃ₗᵢ[ℝ] Split n :=
  (iso n hd).trans ((ℝ ∙ ((iso n hd) e - axis n))ᗮ.reflection)

omit [MeasurableSpace E] [BorelSpace E] in
lemma orientedIso_axis (n : ℕ) (hd : Module.finrank ℝ E=n+1) (e : E) (he : ‖e‖=1) :
    orientedIso n hd e e=axis n := by
  change Submodule.reflection (ℝ ∙ ((iso n hd) e - axis n))ᗮ ((iso n hd) e)=axis n
  apply Submodule.reflection_sub
  rw [(iso n hd).norm_map,he,axis_norm]

theorem sphere_normalized_inner_moments (n : ℕ) (hn : 0<n) (hd : Module.finrank ℝ E=n+1) (e : E) (he : ‖e‖=1) :
    let M (k : ℕ) := (∫ u : sphere (0:E) 1, ⟪e,(u:E)⟫_ℝ^(2*k) ∂(volume : Measure E).toSphere) /
        (volume : Measure E).toSphere.real univ
    M 1=1/((n:ℝ)+1) ∧ M 2=3/(((n:ℝ)+1)*((n:ℝ)+3)) ∧ M 3=15/(((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)) := by
  let g := orientedIso n hd e
  have H := DistanceVariance.Height3.sphereMap_preserving g
  have hMass := H.measure_preimage_equiv univ
  rw [preimage_univ] at hMass
  have hPower (k : ℕ) :
      (∫ u : sphere (0:E) 1, ⟪e,(u:E)⟫_ℝ^(2*k) ∂(volume : Measure E).toSphere) =
      (∫ u : sphere (0:Split n) 1, (u:Split n).snd^(2*k) ∂(volume : Measure (Split n)).toSphere) := by
    have H' := H.integral_comp' (fun u : sphere (0:Split n) 1 ↦ (u:Split n).snd^(2*k))
    rw [← H']
    apply integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    change ⟪e,(u:E)⟫_ℝ^(2*k) = (g (u:E)).snd^(2*k)
    rw [← axis_inner,← orientedIso_axis n hd e he,g.inner_map_map]
  dsimp only
  rw [hPower 1,hPower 2,hPower 3,measureReal_def,hMass,← measureReal_def]
  exact sphere_split_even_moments n hn

end Generic
#print axioms ball_slice_power
#print axioms polar_power
#print axioms sphere_normalized_inner_moments

end DistanceVariance.SphereMoments
