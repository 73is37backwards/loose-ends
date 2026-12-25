module

public import problems.steinerberger_distance_variance.lean.HighDimActual

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction HighDimActual
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
/-- The angular average identity does not depend on the volume normalization. -/
theorem arbitrary_band_kernel_avg {a b:ℝ} (ha:0≤a) (hab:a<b) (e:E) (he:‖e‖=1) (t:ℝ) :
    IntegrableOn (fun y:E => sphericalDistanceKernel y t) (band a b) volume ∧
    (∫ y in band (E:=E) a b, sphericalDistanceKernel y t) =
       (volume : Measure E).toSphere.real univ * shellPot (a^2) (b^2) (Real.sqrt t • e) := by
  let T : Set E := band a b
  let ρ := (volume : Measure E).restrict T
  have : IsFiniteMeasure ρ := ⟨by simpa [ρ,T] using band_mass_finite (E:=E) a b⟩
  let σ := (volume : Measure E).toSphere
  have hn : Integrable (fun y : E => ‖y‖) ρ := by
    simpa [ρ,T,IntegrableOn] using band_integrable (volume : Measure E) a b 1
  have hj : Integrable (fun z : (sphere (0:E) 1) × E => dist (Real.sqrt t • (z.1:E)) z.2)
      (σ.prod ρ) := by
    refine ((integrable_const (Real.sqrt t)).add (hn.comp_snd σ)).mono' (by fun_prop)
      (ae_of_all _ fun z => ?_)
    change ‖dist (Real.sqrt t • (z.1:E)) z.2‖ ≤ Real.sqrt t + ‖z.2‖
    simpa [dist_eq_norm,norm_smul,abs_of_nonneg (Real.sqrt_nonneg _)] using (norm_sub_le (Real.sqrt t • (z.1:E)) z.2)
  have h := integral_integral_swap (μ := σ) (ν := ρ)
    (f := fun u : sphere (0:E) 1 => fun y : E => dist (Real.sqrt t • (u:E)) y) hj
  have hr (u : sphere (0:E) 1) : shellPot (a^2) (b^2) (Real.sqrt t • (u:E)) = shellPot (a^2) (b^2) (Real.sqrt t • e) :=
    shellPot_radial _ _ (by simp [norm_smul,he])
  have ht : T=radialBand (a^2) (b^2) := band_eq_sq _ _ ha (ha.trans hab.le)
  refine ⟨hj.integral_prod_right,?_⟩
  change (∫ u : sphere (0:E) 1, (∫ y in T, dist (Real.sqrt t • (u:E)) y) ∂σ) =
    ∫ y in T, sphericalDistanceKernel y t at h
  simp_rw [ht,←show ∀ x:E, shellPot (a^2) (b^2) x = ∫ y in radialBand (a^2) (b^2),dist x y from fun _=>rfl,hr,integral_const,smul_eq_mul] at h
  simpa only [←ht] using h.symm

theorem arbitrary_band_concavity {a b:ℝ} (ha:0≤a) (hab:a<b) (e:E) (he:‖e‖=1)
    (hK:∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ConcaveOn ℝ (Ici 0) (fun t => shellPot (a^2) (b^2) (Real.sqrt t • e)) := by
  refine ⟨convex_Ici _,?_⟩
  intro t ht u hu α β hα hβ hab'
  obtain ⟨i1,e1⟩ := arbitrary_band_kernel_avg ha hab e he t
  obtain ⟨i2,e2⟩ := arbitrary_band_kernel_avg ha hab e he u
  obtain ⟨i3,e3⟩ := arbitrary_band_kernel_avg ha hab e he (α • t + β • u)
  have h := integral_mono ((i1.const_mul α).add (i2.const_mul β)) i3
    (fun y => (hK y).2 ht hu hα hβ hab')
  change ∫ y in band a b, (α*sphericalDistanceKernel y t + β*sphericalDistanceKernel y u) ≤ _ at h
  rw [integral_add (i1.const_mul α) (i2.const_mul β),integral_const_mul,integral_const_mul,e1,e2,e3] at h
  have : NeZero ((volume : Measure E).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hp := measureReal_univ_pos (μ := (volume : Measure E).toSphere)
  apply (le_of_mul_le_mul_left _ hp)
  simp only [smul_eq_mul] at *
  linarith only [h]

/-- Exact ordinary radii of the unique matched shell and strict comparison of
actual uniform mean distance and variance, at every positive finite volume. -/
theorem fixed_moment_actual (S:Set E) (hS:MeasurableSet S) (hn:volume S≠0) (hf:volume S≠⊤)
    (h2:IntegrableOn (fun x:E=>‖x‖^2) S volume) (h0:∫ x in S,x=0)
    (e:E) (he:‖e‖=1) (hK:∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ∃! p:ℝ×ℝ, 0≤p.1 ∧ p.1<p.2 ∧ volume (band (E:=E) p.1 p.2)=volume S ∧
      (∫ x in band (E:=E) p.1 p.2,‖x‖^2)=(∫ x in S,‖x‖^2) ∧
      (S =ᵐ[volume] band p.1 p.2 ∨
        (avgD (cond volume S) (cond volume S) < avgD (cond volume (band (E:=E) p.1 p.2)) (cond volume (band p.1 p.2)) ∧
          normalizedDistanceVariance (band (E:=E) p.1 p.2)<normalizedDistanceVariance S)) := by
  obtain ⟨p,hp,huniq⟩ := radius_pair_unique (volume:Measure E) S hS (pos_iff_ne_zero.mpr hn) hf h2
  refine ⟨p,⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_⟩,fun q hq=>huniq q ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.1⟩⟩
  let a:=p.1; let b:=p.2
  let T:Set E:=band a b
  by_cases hn' : S =ᵐ[(volume:Measure E)] T
  · exact Or.inl hn'
  right
  let μ : Measure E := (volume S)⁻¹ • volume
  have hS1 : μ S=1 := ENNReal.inv_mul_cancel hn hf
  have hT1 : μ T=1 := by dsimp [μ,T,a,b]; rw [smul_apply,hp.2.2.1,smul_eq_mul,ENNReal.inv_mul_cancel hn hf]
  have hiS : IntegrableOn (fun x:E=>‖x‖^2) S μ := by
    dsimp [μ,IntegrableOn]; rw [Measure.restrict_smul]
    exact h2.smul_measure (ENNReal.inv_ne_top.mpr hn)
  have hiT : IntegrableOn (fun x:E=>‖x‖^2) T μ := by
    dsimp [μ,IntegrableOn]; rw [Measure.restrict_smul]
    exact (band_integrable volume a b 2).smul_measure (ENNReal.inv_ne_top.mpr hn)
  have hm : (∫ x in S,‖x‖^2 ∂μ)=(∫ x in T,‖x‖^2 ∂μ) := by
    dsimp [μ]; rw [Measure.restrict_smul,Measure.restrict_smul,integral_smul_measure,integral_smul_measure]
    rw [hp.2.2.2]
  let F : ℝ→ℝ := fun t => (volume S).toReal⁻¹ * shellPot (a^2) (b^2) (Real.sqrt t • e)
  have hF : ConcaveOn ℝ (Ici 0) F := by
    have H := arbitrary_band_concavity hp.1 hp.2.1 e he hK
    refine ⟨H.1,?_⟩
    intro t ht u hu α β hα hβ hab
    have K := mul_le_mul_of_nonneg_left (H.2 ht hu hα hβ hab) (show 0≤(volume S).toReal⁻¹ from inv_nonneg.mpr ENNReal.toReal_nonneg)
    dsimp [F,a,b]
    simp only [smul_eq_mul] at *
    linarith only [K]
  have hT : T=radialBand (a^2) (b^2) := band_eq_sq a b hp.1 (hp.1.trans hp.2.1.le)
  have hprofile (x:E) : F (‖x‖^2)=∫ y in T,dist x y ∂μ := by
    unfold F μ
    rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,hT]
    congr 1
    apply shellPot_radial
    simp [Real.sqrt_sq (norm_nonneg x),he,norm_smul]
  have hnμ : ¬ S =ᵐ[μ] T := by
    simpa only [μ,Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr hf)] using hn'
  have H := euclidean_band_mean_distance_strict_of_weak μ S T (sq_nonneg a)
    (pow_lt_pow_left₀ hp.2.1 hp.1 (by decide : (2:ℕ)≠0)) hT hS (band_closed a b).measurableSet
    hS1 hT1 hiS hiT hm F hF hprofile e he hnμ
  let ρ := μ.restrict S
  let ν := μ.restrict T
  have hρ : ρ=cond volume S := by simp [ρ,μ,ProbabilityTheory.cond,Measure.restrict_smul]
  have hν : ν=cond volume T := by simp [ν,μ,ProbabilityTheory.cond,Measure.restrict_smul,show volume T=volume S from hp.2.2.1]
  change avgD ρ ρ < avgD ν ν at H
  refine ⟨by simpa only [hρ,hν] using H,?_⟩
  let _ : IsProbabilityMeasure ρ := ⟨by simp [ρ,hS1]⟩
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν,hT1]⟩
  have hcS : ∫ x:E,x ∂ρ=0 := by
    dsimp [ρ,μ]; rw [Measure.restrict_smul,integral_smul_measure,h0,smul_zero]
  have hcT : ∫ x:E,x ∂ν=0 := by
    dsimp [ν,μ]; rw [Measure.restrict_smul,integral_smul_measure,hT,band_center,smul_zero]
  have V1 := centered_pair_variance ρ hiS hcS
  have V2 := centered_pair_variance ν hiT hcT
  change varD ρ=2*(∫ x:E,‖x‖^2 ∂ρ)-(avgD ρ ρ)^2 at V1
  change varD ν=2*(∫ x:E,‖x‖^2 ∂ν)-(avgD ν ν)^2 at V2
  have hnn : 0≤avgD ρ ρ := integral_nonneg (fun _=>integral_nonneg (fun _=>dist_nonneg))
  have hh := (sq_lt_sq₀ hnn (hnn.trans H.le)).mpr H
  have HV : varD ν<varD ρ := by rw [V1,V2,hm]; linarith only [hh]
  simpa only [varD,hρ,hν,normalizedDistanceVariance] using HV

/-- The fixed moment theorem for the actual completed Lebesgue measure in
all dimensions at least three, with centered sets at any positive finite volume. -/
theorem steinerberger_matched_shell (d:ℕ) (hd:3≤d) (S:Set (EuclideanSpace ℝ (Fin d)))
    (hS:NullMeasurableSet S volume) (hn:volume S≠0) (hf:volume S≠⊤)
    (h2:IntegrableOn (fun x:EuclideanSpace ℝ (Fin d)=>‖x‖^2) S volume) (h0:∫ x in S,x=0) :
    ∃! p:ℝ×ℝ, 0≤p.1 ∧ p.1<p.2 ∧ volume (band (E:=EuclideanSpace ℝ (Fin d)) p.1 p.2)=volume S ∧
      (∫ x in band (E:=EuclideanSpace ℝ (Fin d)) p.1 p.2,‖x‖^2)=(∫ x in S,‖x‖^2) ∧
      (S =ᵐ[volume] band p.1 p.2 ∨
        (avgD (cond volume S) (cond volume S) < avgD (cond volume (band (E:=EuclideanSpace ℝ (Fin d)) p.1 p.2)) (cond volume (band p.1 p.2)) ∧
        normalizedDistanceVariance (band (E:=EuclideanSpace ℝ (Fin d)) p.1 p.2)<normalizedDistanceVariance S)) := by
  let : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨B,hB,heq⟩ := hS
  have hm := measure_congr heq
  have hr := Measure.restrict_congr_set heq
  have h2B : IntegrableOn (fun x:E=>‖x‖^2) B volume := by rwa [IntegrableOn,←hr]
  have h0B : (∫ x in B,x)=0 := by rwa [←hr]
  have h2eq : (∫ x in S,‖x‖^2) = (∫ x in B,‖x‖^2) := setIntegral_congr_set heq
  have hlaw : cond (volume:Measure E) S=cond volume B := by rw [ProbabilityTheory.cond,ProbabilityTheory.cond,hm,hr]
  have hv : normalizedDistanceVariance S=normalizedDistanceVariance B := by simp [normalizedDistanceVariance,hlaw]
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let e:=‖x‖⁻¹ • x
  have he : ‖e‖=1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  have H := fixed_moment_actual B hB (hm ▸ hn) (hm ▸ hf) h2B h0B e he (spherical_concavity_all d hd)
  rw [hm,h2eq,hlaw,hv]
  obtain ⟨p,hp,huniq⟩ := H
  use p
  refine ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,?_⟩,?_⟩
  · rcases hp.2.2.2.2 with he'|H'
    · exact Or.inl (heq.trans he')
    · exact Or.inr H'
  · intro q hq
    apply huniq q
    refine ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.1,?_⟩
    rcases hq.2.2.2.2 with he'|H'
    · exact Or.inl (heq.symm.trans he')
    · exact Or.inr H'

end DistanceVariance
#print axioms DistanceVariance.fixed_moment_actual

#print axioms DistanceVariance.steinerberger_matched_shell
