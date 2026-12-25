module

public import problems.steinerberger_sphere_sequence.lean.Support.ShapeComparison
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Function
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- Endpoints are the *squares* of the radii. -/
def radialBand (a b : ℝ) : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem band_meas (a b : ℝ) : MeasurableSet (radialBand (E := E) a b) := by
  let f : E → ℝ := fun x => ‖x‖^2
  have hf : Measurable f := by unfold f; fun_prop
  exact (measurableSet_le (measurable_const (a := a)) hf).inter (measurableSet_le hf (measurable_const (a := b)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma pre_band (g : E ≃ₗᵢ[ℝ] E) (a b : ℝ) : g ⁻¹' radialBand a b = radialBand a b := by
  ext x; simp [radialBand]

def shellPot (a b : ℝ) (x : E) : ℝ := ∫ y in radialBand a b, dist x y

theorem shellPot_radial (a b : ℝ) : IsRadial (shellPot (E := E) a b) := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g
  ext x
  have he : MeasurableEmbedding g := g.toMeasurableEquiv.measurableEmbedding
  have h := g.measurePreserving.setIntegral_preimage_emb he (fun y => dist (g x) y) (radialBand a b)
  simpa only [pre_band,LinearIsometryEquiv.dist_map,comp_apply,shellPot] using h.symm

theorem band_center (a b : ℝ) : ∫ y in radialBand a b, (y:E) = 0 := by
  let g := LinearIsometryEquiv.neg ℝ (E := E)
  have he : MeasurableEmbedding g := g.toMeasurableEquiv.measurableEmbedding
  have h := g.measurePreserving.setIntegral_preimage_emb he (fun y : E => y) (radialBand a b)
  rw [pre_band] at h
  change (∫ y in radialBand a b, -(y:E)) = ∫ y in radialBand a b, (y:E) at h
  rw [integral_neg] at h
  let z : E := ∫ y in radialBand a b, (y:E)
  change -z = z at h
  have hh : (2:ℝ) • z = 0 := by
    rw [two_smul]; calc
      z + z = -z + z := congrArg (fun w => w+z) h.symm
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

/-- Precisely the spherical kernel under discussion: unnormalized uniform
surface measure (its positive constant is immaterial for concavity). -/
def sphericalDistanceKernel (y : E) (t : ℝ) : ℝ :=
  ∫ u : sphere (0:E) 1, dist (Real.sqrt t • (u:E)) y ∂(volume : Measure E).toSphere

theorem band2 (a b : ℝ) (hvol : volume (radialBand (E := E) a b) = 1) :
    IntegrableOn (fun y : E => ‖y‖^2) (radialBand a b) volume := by
  have hf : IntegrableOn (fun _ : E => b) (radialBand a b) volume :=
    integrableOn_const (by simp [hvol])
  apply hf.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (band_meas a b)] with x hx
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx.2

theorem kernel_avg (a b : ℝ) (hv : volume (radialBand (E := E) a b) = 1)
    (e : E) (he : ‖e‖ = 1) (t : ℝ) :
    IntegrableOn (fun y : E => sphericalDistanceKernel y t) (radialBand a b) volume ∧
    (∫ y in radialBand (E := E) a b, sphericalDistanceKernel y t) =
       (volume : Measure E).toSphere.real univ * shellPot a b (Real.sqrt t • e) := by
  let T := radialBand (E := E) a b
  let ρ := (volume : Measure E).restrict T
  have : IsProbabilityMeasure ρ := ⟨by simpa [ρ,T] using hv⟩
  let σ := (volume : Measure E).toSphere
  have hn : Integrable (fun y : E => ‖y‖) ρ := by
    refine ((integrable_const (1:ℝ)).add (band2 a b hv)).mono' (by fun_prop)
      (ae_of_all _ fun y => ?_)
    change ‖‖y‖‖ ≤ 1 + ‖y‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith only [sq_nonneg (‖y‖-1/2)]
  have hj : Integrable (fun z : (sphere (0:E) 1) × E => dist (Real.sqrt t • (z.1:E)) z.2)
      (σ.prod ρ) := by
    refine ((integrable_const (Real.sqrt t)).add (hn.comp_snd σ)).mono' (by fun_prop)
      (ae_of_all _ fun z => ?_)
    change ‖dist (Real.sqrt t • (z.1:E)) z.2‖ ≤ Real.sqrt t + ‖z.2‖
    simpa [dist_eq_norm,norm_smul,abs_of_nonneg (Real.sqrt_nonneg _)] using (norm_sub_le (Real.sqrt t • (z.1:E)) z.2)
  have h := integral_integral_swap (μ := σ) (ν := ρ)
    (f := fun u : sphere (0:E) 1 => fun y : E => dist (Real.sqrt t • (u:E)) y) hj
  have hr (u : sphere (0:E) 1) : shellPot a b (Real.sqrt t • (u:E)) = shellPot a b (Real.sqrt t • e) :=
    shellPot_radial a b (by simp [norm_smul,he])
  refine ⟨hj.integral_prod_right,?_⟩
  change (∫ u : sphere (0:E) 1, shellPot a b (Real.sqrt t • (u:E)) ∂σ) =
    ∫ y in radialBand (E := E) a b, sphericalDistanceKernel y t at h
  simp_rw [hr,integral_const,smul_eq_mul] at h
  exact h.symm

/-- Integrating the (published) spherical kernel concavity over an actual
volume-one shell gives its radial squared-coordinate potential concavity. -/
theorem shellPot_concave_of_kernel [Nontrivial E] (a b : ℝ)
    (hv : volume (radialBand (E := E) a b) = 1) (e : E) (he : ‖e‖ = 1)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ConcaveOn ℝ (Ici 0) (fun t => shellPot a b (Real.sqrt t • e)) := by
  refine ⟨convex_Ici _,?_⟩
  intro t ht u hu α β hα hβ hab
  obtain ⟨i1,e1⟩ := kernel_avg a b hv e he t
  obtain ⟨i2,e2⟩ := kernel_avg a b hv e he u
  obtain ⟨i3,e3⟩ := kernel_avg a b hv e he (α • t + β • u)
  have h := integral_mono ((i1.const_mul α).add (i2.const_mul β)) i3
    (fun y => (hK y).2 ht hu hα hβ hab)
  change ∫ y in radialBand (E := E) a b, (α*sphericalDistanceKernel y t + β*sphericalDistanceKernel y u) ≤ _ at h
  rw [integral_add (i1.const_mul α) (i2.const_mul β),integral_const_mul,integral_const_mul,e1,e2,e3] at h
  have : NeZero ((volume : Measure E).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hp := measureReal_univ_pos (μ := (volume : Measure E).toSphere)
  apply (le_of_mul_le_mul_left _ hp)
  simp only [smul_eq_mul] at *
  linarith only [h]

theorem shellPot_strictConcave_of_kernel [Nontrivial E] (a b : ℝ)
    (hv : volume (radialBand (E := E) a b) = 1) (e : E) (he : ‖e‖ = 1)
    (hK : ∀ y : E, StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    StrictConcaveOn ℝ (Ici 0) (fun t => shellPot a b (Real.sqrt t • e)) := by
  refine ⟨convex_Ici _,?_⟩
  intro t ht u hu htu α β hα hβ hab
  obtain ⟨i1,e1⟩ := kernel_avg a b hv e he t
  obtain ⟨i2,e2⟩ := kernel_avg a b hv e he u
  obtain ⟨i3,e3⟩ := kernel_avg a b hv e he (α • t + β • u)
  let ρ := (volume : Measure E).restrict (radialBand a b)
  have : IsProbabilityMeasure ρ := ⟨by simpa [ρ] using hv⟩
  let f : E → ℝ := fun y => α*sphericalDistanceKernel y t + β*sphericalDistanceKernel y u
  let g : E → ℝ := fun y => sphericalDistanceKernel y (α • t + β • u)
  have hi : Integrable f ρ := (i1.const_mul α).add (i2.const_mul β)
  have hg : Integrable g ρ := i3
  have hp (y : E) : f y < g y := (hK y).2 ht hu htu hα hβ hab
  have h : (∫ y, f y ∂ρ) < ∫ y, g y ∂ρ := by
    refine lt_of_le_of_ne (integral_mono hi hg (fun y => (hp y).le)) ?_
    intro eq
    obtain ⟨y,hy⟩ := ((integral_eq_iff_of_ae_le hi hg (ae_of_all _ fun y => (hp y).le)).mp eq).exists
    exact (hp y).ne hy
  change (∫ y in radialBand (E := E) a b, (α*sphericalDistanceKernel y t + β*sphericalDistanceKernel y u)) <
    ∫ y in radialBand (E := E) a b, sphericalDistanceKernel y (α • t + β • u) at h
  rw [integral_add (i1.const_mul α) (i2.const_mul β),integral_const_mul,integral_const_mul,e1,e2,e3] at h
  have : NeZero ((volume : Measure E).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hp := measureReal_univ_pos (μ := (volume : Measure E).toSphere)
  apply (lt_of_mul_lt_mul_left _ hp.le)
  simp only [smul_eq_mul] at *
  linarith only [h]

end DistanceVariance
#print axioms DistanceVariance.shellPot_concave_of_kernel
#print axioms DistanceVariance.band_center

#print axioms DistanceVariance.shellPot_strictConcave_of_kernel
