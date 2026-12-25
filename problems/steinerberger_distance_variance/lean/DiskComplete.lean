module

public import problems.steinerberger_distance_variance.lean.DiskMeanIntegral
public import problems.steinerberger_distance_variance.lean.ProjectionMoments
public import problems.steinerberger_distance_variance.lean.TwoThreeBall
public import problems.steinerberger_distance_variance.lean.VolumeScaling

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Metric Function
open DistanceVariance.PlanarGini DistanceVariance.BallReduction
namespace DistanceVariance.DiskSlice
private def A := Ioc (-π/2) (π/2)
private def η : Measure ℝ := volume.restrict A
def ν : Measure ℂ := volume.restrict B
private instance : IsFiniteMeasure η := ⟨by simp [η,A]⟩
private instance : IsFiniteMeasure ν := ⟨by simp [ν,B]⟩
lemma area : (volume:Measure ℂ) B = ENNReal.ofReal π := by simp [B,←NNReal.coe_real_pi]
private lemma angle_mass : η.real univ=π := by
  simp [η,Measure.real,A,Real.volume_Ioc,show 0≤π/2- -π/2 by linarith [Real.pi_pos]]; ring

theorem raw_pair : avgD ν ν = π*128/45 := by
  let f:=fun (p:ℂ × ℂ) (θ:ℝ)=>|projection θ (p.1-p.2)|
  have hold : Integrable (fun z:ℂ=>‖z‖) ν := (continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  have hd : Integrable (fun p:ℂ × ℂ=>‖p.1-p.2‖) (ν.prod ν) :=
    ((hold.comp_fst ν).add (hold.comp_snd ν)).mono' (by fun_prop) (ae_of_all _ fun p=>by simpa using norm_sub_le p.1 p.2)
  have fbound (θ:ℝ) (z:ℂ) : |projection θ z| ≤ ‖z‖ := by
    have e : projection θ z = ‖z‖*cos (θ-z.arg) := by rw [projection,Real.cos_sub,←Complex.norm_mul_cos_arg z,←Complex.norm_mul_sin_arg z]; ring
    rw [e,abs_mul,abs_norm]; exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have hi : Integrable (uncurry f) ((ν.prod ν).prod η) := (hd.comp_fst η).mono' (by dsimp [uncurry,f]; fun_prop [projection])
       (ae_of_all _ fun z=>by simpa [f,uncurry] using fbound z.2 (z.1.1-z.1.2))
  have integral_angle (θ:ℝ) : ∫ p:ℂ × ℂ,f p θ ∂ν.prod ν = 256/45 := by
    have iP := hd.mono' (by dsimp only [f]; fun_prop [projection] : AEStronglyMeasurable (fun p:ℂ × ℂ=>f p θ) (ν.prod ν))
       (ae_of_all _ fun z => by simpa [f] using fbound θ (z.1-z.2))
    rw [integral_prod _ iP]
    have row (x:ℂ) : (∫ y:ℂ, f (x,y) θ ∂ν)= H (projection θ x) := by
      have ep (y:ℂ) : f (x,y) θ=|projection θ x-projection θ y| := by unfold f; rw [proj_sub']
      simp_rw [ep]; exact disk_projection θ (fun q=>|projection θ x-q|)
    simp_rw [row]; exact (disk_projection θ H).trans scalar_disk_total
  have integral_point (p:ℂ × ℂ) : (∫ θ,f p θ ∂η)=2*‖p.1-p.2‖ := (angular_linear_moments (p.1-p.2)).1
  have H := integral_integral_swap (μ:=ν.prod ν) (ν:=η) (f:=f) hi
  simp_rw [integral_point,integral_angle] at H
  rw [integral_const_mul,integral_const,smul_eq_mul,angle_mass,integral_prod _ hd] at H
  unfold avgD; simp_rw [dist_eq_norm]; linarith only [H]

theorem raw_moment : (∫ z:ℂ, ‖z‖^2 ∂ν) = π/2 := by
  have h (z:ℂ) : ‖z‖^2=z.re^2+z.im^2 := by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have h1 : Integrable (fun z:ℂ=>z.re^2) ν := ((Complex.continuous_re.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  have h2 : Integrable (fun z:ℂ=>z.im^2) ν := ((Complex.continuous_im.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  have re : (∫ z:ℂ, z.re^2 ∂ν)=π/4 := by
    have H:=disk_abs_real (fun x:ℝ=>x^2) (continuous_id.pow 2)
    simp only [sq_abs] at H
    have eq (s:ℝ): w s*s^2=s^2*Real.sqrt (1-s^2) := mul_comm _ _
    simp_rw [eq] at H; rw [ProjectionMoments.projected_ball_norm] at H; change (∫ z in B,z.re^2)=π/4; linarith
  have im : (∫ z:ℂ,z.im^2 ∂ν)=(∫ z:ℂ,z.re^2 ∂ν) := by simpa [projection,ν] using disk_projection (π/2) (fun x:ℝ=>x^2)
  simp_rw [h]; rw [integral_add h1 h2,im,re]; ring
theorem raw_center : ∫ z:ℂ,z ∂ν = 0 := by
  let g:=LinearIsometryEquiv.neg ℝ (E:=ℂ)
  have H:=g.measurePreserving.setIntegral_preimage_emb g.toMeasurableEquiv.measurableEmbedding (fun z:ℂ=>z) B
  have hp : g ⁻¹' B=B:=by ext x; simp [B,mem_ball]
  rw [hp] at H
  change (∫ x:ℂ, -x ∂ν)=∫ x:ℂ,x ∂ν at H
  rw [integral_neg] at H; exact neg_eq_self.mp H

def areaMeasure : Measure ℂ := (ENNReal.ofReal π)⁻¹ • volume
lemma area_ball : areaMeasure B=1 := by simp [areaMeasure,area,ENNReal.inv_mul_cancel,Real.pi_pos]
lemma raw_restrict : areaMeasure.restrict B=(ENNReal.ofReal π)⁻¹ • ν := by rw [areaMeasure,Measure.restrict_smul]; rfl
lemma factor : ((ENNReal.ofReal π)⁻¹).toReal = π⁻¹ := by simp [ENNReal.toReal_ofReal Real.pi_pos.le]
theorem normalized_disk_mean : avgD (areaMeasure.restrict B) (areaMeasure.restrict B) = diskMean := by
  rw [raw_restrict]; unfold avgD
  simp_rw [integral_smul_measure,smul_eq_mul,factor,integral_const_mul]
  change π⁻¹*(π⁻¹*avgD ν ν)=diskMean
  rw [raw_pair]; unfold diskMean; field_simp
theorem normalized_disk_moment : (∫ x in B, ‖x‖^2 ∂areaMeasure)=1/2 := by
  rw [raw_restrict,integral_smul_measure,smul_eq_mul,factor,raw_moment]; field_simp
theorem normalized_disk_center : (∫ x in B,x ∂areaMeasure)=0 := by
  rw [raw_restrict,integral_smul_measure,raw_center,smul_zero]
theorem normalized_disk_pot (z:ℂ) : diskG (‖z‖^2)=potential (areaMeasure.restrict B) z := by
  rw [diskG_at,potential,raw_restrict,integral_smul_measure,smul_eq_mul,factor]; simp [raw,ν,div_eq_inv_mul]

/-- Every distinct centered measurable planar competitor of disk area has strictly larger
actual variance, assuming only finite second moment. No external geometric premises. -/
theorem planar_disk_strict (S:Set ℂ) (hmeas:MeasurableSet S) (hvol:areaMeasure S=1)
    (h2:IntegrableOn (fun z:ℂ=>‖z‖^2) S areaMeasure) (hc: (∫ z in S,z ∂areaMeasure)=0)
    (hne:¬ S =ᵐ[areaMeasure] B) :
    varD (areaMeasure.restrict B) < varD (areaMeasure.restrict S) := by
  let σ:=areaMeasure.restrict S
  have : IsProbabilityMeasure σ := ⟨by simpa [σ] using hvol⟩
  have H:=planar_mean_sq_le σ h2
  have hfirst : Integrable (fun z:ℂ=>‖z‖) σ := ((integrable_const (1:ℝ)).add h2).mono' (by fun_prop) (ae_of_all _ fun z=>by simp; nlinarith only [sq_nonneg (‖z‖-1/2)])
  have hdist : Integrable (fun p:ℂ × ℂ=>‖p.1-p.2‖) (σ.prod σ) := ((hfirst.comp_fst σ).add (hfirst.comp_snd σ)).mono' (by fun_prop) (ae_of_all _ fun p=>by simpa using norm_sub_le p.1 p.2)
  rw [integral_prod _ hdist] at H
  have Hco : (avgD σ σ)^2≤π^2/6*∫ z,‖z‖^2 ∂σ := by simpa [avgD,dist_eq_norm] using H
  exact two_ball_strict areaMeasure S hmeas hvol area_ball h2 hc normalized_disk_center (1:ℂ) (by simp) normalized_disk_moment normalized_disk_mean diskG normalized_disk_pot diskG_slope Hco hne

#print axioms normalized_disk_mean
#print axioms normalized_disk_moment
#print axioms planar_disk_strict
end DistanceVariance.DiskSlice
