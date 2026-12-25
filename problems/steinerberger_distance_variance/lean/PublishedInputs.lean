module

public import problems.steinerberger_distance_variance.lean.HighDimension
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Exactly the normalized sphere-distance function in Frank--Matzke with exponent one. -/
def unitSpherePotential (e : E) (t : ℝ) : ℝ :=
  (∫ u : UnitSphere E, dist (Real.sqrt t • e) (u:E) ∂(volume : Measure E).toSphere) /
    (volume : Measure E).toSphere.real univ

omit [Nontrivial E] in
lemma unitSpherePotential_identity (e:E) (he:‖e‖=1) (t:ℝ) :
    unitSpherePotential e t =
      sphericalDistanceKernel e t / (volume : Measure E).toSphere.real univ := by
  have H := sphericalKernel_swap e he 1 t
  simp only [Real.sqrt_one,one_smul] at H
  unfold unitSpherePotential
  congr 1
  rw [← H]
  simp [sphericalDistanceKernel,dist_comm]

omit [Nontrivial E] in
lemma sphericalKernel_scale (e:E) (r t:ℝ) (hr:0<r) :
    sphericalDistanceKernel (r • e) t = r*sphericalDistanceKernel e (t/r^2) := by
  have hh : r*Real.sqrt (t/r^2)=Real.sqrt t := by
    rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hr.le]; field_simp
  unfold sphericalDistanceKernel
  rw [← integral_const_mul]
  apply integral_congr_ae; apply ae_of_all; intro u
  change dist (Real.sqrt t • (u:E)) (r • e) = _
  rw [← hh, ← smul_smul,dist_smul₀,Real.norm_of_nonneg hr.le]

/-- A single *weak* concavity assertion for the normalized angular average of
the distance to a unit sphere implies every spherical-kernel input in the theorem.
The zero radius is treated separately. -/
theorem kernels_concave_of_normalized_unit (e:E) (he:‖e‖=1)
    (h : ConcaveOn ℝ (Ici 0) (unitSpherePotential e)) (y:E) :
    ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y) := by
  let M := (volume : Measure E).toSphere.real univ
  have : NeZero ((volume : Measure E).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hM : 0 < M := measureReal_univ_pos
  have hk (t:ℝ) : sphericalDistanceKernel e t = M * unitSpherePotential e t := by
    rw [unitSpherePotential_identity e he]; change _ = M*(_/M); field_simp
  by_cases hy : y=0
  · subst y
    have hz : sphericalDistanceKernel (0:E) = fun t => M * Real.sqrt t := by
      ext t
      have hu (u:UnitSphere E) : ‖(u:E)‖=1 := by simp
      simp only [sphericalDistanceKernel,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),hu,mul_one,integral_const,smul_eq_mul,M]
    rw [hz]
    exact Real.strictConcaveOn_sqrt.concaveOn.smul hM.le
  let r := ‖y‖
  have hr : 0<r := norm_pos_iff.mpr hy
  have hp (t:ℝ) : sphericalDistanceKernel y t = (r*M)*unitSpherePotential e (t/r^2) := by
    have hh := sphericalKernel_radial (E:=E) t (a:=y) (b:=r • e) (by simp [norm_smul,r,he])
    rw [show sphericalDistanceKernel y t = sphericalDistanceKernel (r • e) t from hh,
      sphericalKernel_scale e r t hr,hk]
    ring
  refine ⟨convex_Ici _,?_⟩; intro x hx z hz a b ha hb hab
  have hh := h.2 (div_nonneg (by exact hx) (sq_nonneg r)) (div_nonneg (by exact hz) (sq_nonneg r))
    ha hb hab
  change a*sphericalDistanceKernel y x+b*sphericalDistanceKernel y z ≤ sphericalDistanceKernel y (a*x+b*z)
  simp only [hp]
  change a*unitSpherePotential e (x/r^2) + b*unitSpherePotential e (z/r^2) ≤ _ at hh
  have H := mul_le_mul_of_nonneg_left hh (mul_nonneg hr.le hM.le)
  have hh2 : (a*x+b*z)/r^2 = a*(x/r^2)+b*(z/r^2) := by ring
  rw [hh2]
  simp only [smul_eq_mul] at H
  linarith only [H]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma homothety_natural_band {k a b:ℝ} (hk:0<k) (ha:0≤a) (hb:0≤b) :
    k • (band (E:=E) a b) = band (k*a) (k*b) := by
  rw [band_eq_sq a b ha hb,band_eq_sq (k*a) (k*b) (mul_nonneg hk.le ha) (mul_nonneg hk.le hb)]
  change k • radialBand (E:=E) (a^2) (b^2) = radialBand ((k*a)^2) ((k*b)^2)
  rw [homothety_band hk,mul_pow,mul_pow]

omit [Nontrivial E] in
/-- Standard unit-ball-volume shells scale exactly to the internal volume-one coordinate. -/
theorem unit_width_scale (s:ℝ) (hs:0≤s) :
    radius (dimension E) (unitWidth E) • shell (E:=E) 1 s =
      unitAnnulus (E:=E) (unitWidth E*s) := by
  let d := dimension E
  let w := unitWidth E
  have hw : 0<w := inv_pos.mpr (unitvol_pos volume)
  have hk : 0<radius d w := Real.rpow_pos_of_pos hw _
  have rm (z:ℝ) (hz:0≤z) : radius d (w*z)=radius d w * radius d z := Real.mul_rpow hw.le hz
  change radius d w • band (E:=E) (radius d s) (radius d (s+1)) =
    band (radius d (w*s)) (radius d (w*s+w))
  rw [homothety_natural_band hk (radius_nonneg _ hs) (radius_nonneg _ (by linarith)),
    ← rm _ hs, ← rm _ (by linarith : 0≤s+1)]
  congr 2
  ring

/-- Literal source normalization: the ball has radius one, the annulus has inner
radius r and outer radius (1+r^d)^(1/d). No asserted scaling identity is assumed. -/
theorem cavity_of_unit_ball (h :
    ∃ r : ℝ, 0<r ∧ normalizedDistanceVariance
      (band (E:=E) r (radius (dimension E) (1+r^(dimension E)))) <
      normalizedDistanceVariance (closedBall (0:E) 1)) :
    ∃ u : ℝ, 0<u ∧ uniformDistanceVariance (unitAnnulus (E:=E) u) <
      uniformDistanceVariance (unitAnnulus (E:=E) 0) := by
  obtain ⟨r,hr,hl⟩ := h
  let d := dimension E
  let s := r^d
  let w := unitWidth E
  let k := radius d w
  have hd : 0<d := Module.finrank_pos
  have hs : 0<s := pow_pos hr _
  have hw : 0<w := inv_pos.mpr (unitvol_pos volume)
  have hk : 0<k := Real.rpow_pos_of_pos hw _
  have hz : shell (E:=E) 1 0 = closedBall 0 1 := by
    rw [shell,radius_zero _ hd,zero_add]; simpa [radius] using band_zero_eq_ball (E:=E) 1
  have hb : shell (E:=E) 1 s = band r (radius d (1+r^d)) := by
    change band (radius d (r^d)) (radius d (s+1)) = _
    rw [pow_radius _ hd hr.le,add_comm]
  change normalizedDistanceVariance (band (E:=E) r (radius d (1+r^d))) < _ at hl
  rw [← hz, ← hb] at hl
  have H := mul_lt_mul_of_pos_left hl (sq_pos_of_pos hk)
  rw [← normalized_variance_scale k hk,← normalized_variance_scale k hk] at H
  change normalizedDistanceVariance (radius d w • shell (E:=E) 1 s) <
    normalizedDistanceVariance (radius d w • shell (E:=E) 1 0) at H
  rw [unit_width_scale s hs.le,unit_width_scale 0 le_rfl,mul_zero,
    normalized_eq_unit (unitAnnulus_mass _ (mul_nonneg hw.le hs.le)),normalized_eq_unit (unitAnnulus_mass 0 le_rfl)] at H
  exact ⟨w*s,mul_pos hw hs,H⟩

/-- The value at zero is included by proved continuity, not by strengthening the external source. -/
lemma concave_Ici_of_cont_Ioi {f:ℝ → ℝ} (hc : Continuous f) (h:ConcaveOn ℝ (Ioi 0) f) :
    ConcaveOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici _,?_⟩; intro x hx z hz a b ha hb hab
  let D := {t : ℝ | a*f (x+t)+b*f (z+t) ≤ f (a*(x+t)+b*(z+t))}
  have hD : IsClosed D := isClosed_le (by fun_prop) (by fun_prop)
  have incl : Ioi (0:ℝ) ⊆ D := by
    intro t ht
    have hx' : 0 ≤ x := hx
    have hz' : 0 ≤ z := hz
    have ht' : 0 < t := ht
    exact h.2 (show x+t ∈ Ioi (0:ℝ) from by change 0<x+t; linarith)
      (show z+t ∈ Ioi (0:ℝ) from by change 0<z+t; linarith) ha hb hab
  have hh : (0:ℝ) ∈ D := closure_minimal incl hD (by simp)
  simpa only [D,mem_ofPred_eq,add_zero,smul_eq_mul] using hh

/-- Literal normalized external inputs only. The first is weak concavity *only on (0,∞)*
of the unit-sphere mean at a single fixed unit direction (Frank--Matzke, (21) / proof of
Proposition 11 with beta=1). The second is the source's actual comparison for closed unit
ball and volume-matched annulus with the displayed natural radii (Lavault Thm. 2(5)).
All transfers, strong negative type, attainment, strict rigidity, and nonconvexity are proved. -/
theorem steinerberger_shape_from_published (d : ℕ) (hd : 5 ≤ d) (v : ℝ) (hv : 0 < v)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖=1)
    (frank_matzke : ConcaveOn ℝ (Ioi 0) (unitSpherePotential e))
    (lavault : ∃ r : ℝ, 0<r ∧ normalizedDistanceVariance
      (band (E:=EuclideanSpace ℝ (Fin d)) r ((1+r^d)^((d:ℝ)⁻¹))) <
      normalizedDistanceVariance (closedBall (0:EuclideanSpace ℝ (Fin d)) 1)) :
    (∃ S : Set (EuclideanSpace ℝ (Fin d)), volume S = ENNReal.ofReal v ∧ IsExtendedMinimizer S) ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsExtendedMinimizer S →
      ∃ z : EuclideanSpace ℝ (Fin d), ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (translateDomain S z =ᵐ[volume] radialBand a b) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → ¬ K =ᵐ[volume] S := by
  let : NeZero d := ⟨by omega⟩
  have hc : Continuous (unitSpherePotential e) := by
    simp_rw [funext (unitSpherePotential_identity e he)]
    exact (sphericalKernel_continuous e).div_const _
  apply high_dimensional_shape_of_weak d hd v hv
    (kernels_concave_of_normalized_unit e he (concave_Ici_of_cont_Ioi hc frank_matzke))
  apply cavity_of_unit_ball
  simpa [DistanceVariance.AnnulusMoments.dimension,DistanceVariance.AnnulusMoments.radius] using lavault

end DistanceVariance
#print axioms DistanceVariance.kernels_concave_of_normalized_unit
#print axioms DistanceVariance.cavity_of_unit_ball

#print axioms DistanceVariance.steinerberger_shape_from_published
