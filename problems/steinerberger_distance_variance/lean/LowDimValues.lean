module

public import problems.steinerberger_distance_variance.lean.FourMeanTransport
public import problems.steinerberger_distance_variance.lean.OneComplete

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction Module
open scoped ENNReal Pointwise
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def lowDimUnitBallVariance : ℕ→ℝ
  | 1 => 2/9
  | 2 => 1-(128/(45*Real.pi))^2
  | 3 => 174/1225
  | 4 => 4/3-(16384/(4725*Real.pi))^2
  | _ => 0

/-- All dimensions, independent of any closed formula for the mean distance. -/
theorem standard_variance (d:ℕ) (hd:finrank ℝ E=d) (h:0<d) :
    normalizedDistanceVariance (standardBall (E:=E))=2*((d:ℝ)/(d+2))-(standardMean E)^2 := by
  let μ:Measure E:=ballMeasure.restrict standardBall
  have : IsProbabilityMeasure μ:=⟨by simpa [μ] using ballMeasure_mass (standardBall (E:=E)) rfl⟩
  have h2: Integrable (fun x:E=>‖x‖^2) μ:=by
    simp only [μ,ballMeasure,Measure.restrict_smul]
    exact (ball_second_finite (0:E) 1).smul_measure (ENNReal.inv_ne_top.mpr standardBall_nonzero)
  have K:=centered_pair_variance μ h2 ballMeasure_center
  change varD μ=2*(∫ x in standardBall (E:=E),‖x‖^2 ∂ballMeasure)-(standardMean E)^2 at K
  rw [ballMeasure_second d hd h] at K
  change varD (ballMeasure.restrict standardBall)=_ at K
  rw [ballMeasure_law standardBall rfl] at K; exact K

/-- The four exact unit-radius constants of the low-dimensional phase, with no supplied ball means. -/
theorem exact_low_dim_unit_ball (d:ℕ) (h1:1≤d) (h4:d≤4) (hd:finrank ℝ E=d) :
    normalizedDistanceVariance (standardBall (E:=E))=lowDimUnitBallVariance d := by
  rw [standard_variance d hd h1]
  interval_cases d
  · let g:E ≃ₗᵢ[ℝ] ℝ:= ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr.trans
          (((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))).repr.symm)
    have h : standardMean ℝ=2/3 := real_ball_mean_exact
    rw [standardMean_isometry g,h]; norm_num [lowDimUnitBallVariance]
  · let g:E ≃ₗᵢ[ℝ] ℂ:= (((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr).trans Complex.orthonormalBasisOneI.repr.symm
    have h : standardMean ℂ=diskMean := by
      have HB : DiskSlice.areaMeasure=ballMeasure (E:=ℂ) := by
        unfold DiskSlice.areaMeasure ballMeasure; rw [show standardBall (E:=ℂ)=DiskSlice.B from rfl,DiskSlice.area]
      simpa only [standardMean,HB,show DiskSlice.B=standardBall from rfl] using DiskSlice.normalized_disk_mean
    rw [standardMean_isometry g,h]; norm_num [lowDimUnitBallVariance,diskMean]
  · obtain ⟨e,he⟩:=exists_ne (0:E); let u:=‖e‖⁻¹ • e
    have hu : ‖u‖=1:=by rw [show u=‖e‖⁻¹ • e from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_pos_iff.mpr he).ne']
    have K (y:E) (t:ℝ) : sphericalDistanceKernel y t = (volume:Measure E).toSphere.real univ * ProjectedKernel.mean3 ‖y‖ (Real.sqrt t) := by
      rw [DistanceVariance.Height3.three_sphericalDistanceKernel y hd,DistanceVariance.Height3.three_sphere_mass hd]
    have h : standardMean E=36/35 := ballMeasure_mean.trans (three_ball_mean hd u hu K)
    rw [h]; norm_num [lowDimUnitBallVariance]
  · let g:E ≃ₗᵢ[ℝ] E4pure:=((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr
    rw [standardMean_isometry g,standard_four_mean]; norm_num [lowDimUnitBallVariance,fourMean]

theorem exact_low_dim_ball (d:ℕ) (h1:1≤d) (h4:d≤4) (hd:finrank ℝ E=d)
    (z:E) (r:ℝ) (hr:0<r) : normalizedDistanceVariance (ball z r)=r^2*lowDimUnitBallVariance d := by
  rw [ball_variance_center,←exact_low_dim_unit_ball d h1 h4 hd,←normalized_variance_scale r hr]
  congr 1; unfold standardBall; rw [smul_ball hr.ne',smul_zero,Real.norm_of_nonneg hr.le,mul_one]

#print axioms exact_low_dim_unit_ball
#print axioms exact_low_dim_ball
end DistanceVariance
