module

public import problems.steinerberger_distance_variance.lean.ProjectionAveraging
public import problems.steinerberger_distance_variance.lean.ProjectedKernel
public import problems.steinerberger_distance_variance.lean.ShellKernel

@[expose] public section


noncomputable section
namespace DistanceVariance.ProjectionBridge
open MeasureTheory Set Metric ProjectionAveraging ProjectedKernel

/-- Scalar kernel arising by projecting two uniform directions into a fixed
three-plane. u and w are their nonnegative projection lengths. -/
def projected (r u w t : ℝ) : ℝ := mean3 (r*w) (Real.sqrt (t*u^2))

theorem projected_concave {r u w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :
    ConcaveOn ℝ (Ici 0) (projected r u w) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy p q hp hq hpq
  have H := (squared_radius_concave (mul_nonneg hr hw)).2
    (show x*u^2 ∈ Ici 0 by exact mul_nonneg (show 0 ≤ x from hx) (sq_nonneg u))
    (show y*u^2 ∈ Ici 0 by exact mul_nonneg (show 0 ≤ y from hy) (sq_nonneg u))
    hp hq hpq
  have h : p • (x*u^2) + q • (y*u^2) = (p • x + q • y)*u^2 := by
    simp only [smul_eq_mul]; ring
  rw [h] at H
  exact H

theorem projected_strict_chord {r u w x y p q : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hu : 0 < u) (hx : 0 ≤ x) (hxy : x < y) (h : (r*w)^2 < y*u^2)
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) :
    p*projected r u w x + q*projected r u w y < projected r u w (p*x+q*y) := by
  have H := strict_chord (mul_nonneg hr hw) (mul_nonneg hx (sq_nonneg u))
    (mul_lt_mul_of_pos_right hxy (sq_pos_of_pos hu)) h hp hq hpq
  rw [show p*(x*u^2)+q*(y*u^2)=(p*x+q*y)*u^2 by ring] at H
  exact H

variable {A : Type*} [MeasurableSpace A] (μ : Measure A) (U W : A → ℝ)


theorem projection_average_concave (hW : ∀ a, 0 ≤ W a) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hI : ∀ t, 0 ≤ t → Integrable (fun a => projected r (U a) (W a) t) μ) :
    ConcaveOn ℝ (Ici 0) (fun t => c*(∫ a, projected r (U a) (W a) t ∂μ)) :=
  integral_concave μ (fun a => projected_concave hr (hW a)) hI hc

/-- The nondegenerate projected-length law has positive measure at pairs with
a large first length and arbitrarily small second length. A single such
positive-measure event per upper endpoint suffices. -/
theorem projection_average_strict (hW : ∀ a, 0 ≤ W a) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hI : ∀ t, 0 ≤ t → Integrable (fun a => projected r (U a) (W a) t) μ)
    (hpos : ∀ y, 0 < y → 0 < μ {a | 0 < U a ∧ (r*W a)^2 < y*(U a)^2}) :
    StrictConcaveOn ℝ (Ici 0) (fun t => c*(∫ a, projected r (U a) (W a) t ∂μ)) := by
  refine integral_strict_concave μ (fun a => projected_concave hr (hW a)) hI ?_ hc
  intro x y hx hxy p q hp hq hpq
  apply (hpos y (hx.trans_lt hxy)).trans_le
  apply measure_mono
  intro a ha
  exact projected_strict_chord hr (hW a) ha.1 hx hxy ha.2 hp hq hpq

/-- Independence and nondegenerate one-dimensional projection lengths imply
the preceding positive-measure event. -/
theorem positive_product_event (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {r : ℝ} (hr : 0 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hlarge : 0 < ρ (Ioi δ)) (hsmall : ∀ ε > 0, 0 < ρ (Ioo 0 ε)) :
    ∀ y > 0, 0 < (ρ.prod ρ) {z : ℝ × ℝ | 0 < z.1 ∧ (r*z.2)^2 < y*z.1^2} := by
  intro y hy
  let ε := Real.sqrt y*δ/(r+1)
  have he : 0 < ε := div_pos (mul_pos (Real.sqrt_pos.mpr hy) hδ) (by linarith)
  have H : 0 < (ρ.prod ρ) (Ioi δ ×ˢ Ioo 0 ε) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hlarge.ne' (hsmall ε he).ne'
  apply H.trans_le
  apply measure_mono
  intro z hz
  have h1 : δ < z.1 := hz.1
  have h20 : 0 < z.2 := hz.2.1
  have h2 : z.2 < ε := hz.2.2
  have hε : (r+1)*ε = Real.sqrt y*δ := by dsimp [ε]; field_simp
  have h3 : r*z.2 < Real.sqrt y*z.1 := by
    calc
      r*z.2 < (r+1)*z.2 := by linarith
      _ < (r+1)*ε := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = Real.sqrt y*δ := hε
      _ < Real.sqrt y*z.1 := mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr hy)
  refine ⟨hδ.trans h1,?_⟩
  have := (sq_lt_sq₀ (mul_nonneg hr h20.le) (mul_nonneg (Real.sqrt_nonneg _) (hδ.trans h1).le)).mpr h3
  simp only [mul_pow,Real.sq_sqrt hy.le] at this ⊢
  exact this

section GeometricSupport
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (σ : Measure E) [σ.IsAddHaarMeasure]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1

/-- Raw uniform surface measure suffices for proving strictness of chords. -/
theorem projection_large_mass (P : E →L[ℝ] F) (e : E) (he : ‖e‖ = 1)
    (hp : ‖P e‖=1) :
    0 < σ.toSphere {u : Sphere E | (1:ℝ)/2 < ‖P (u:E)‖} := by
  apply IsOpen.measure_pos
  · exact isOpen_lt continuous_const (P.continuous.comp continuous_subtype_val).norm
  · exact ⟨⟨e,by simpa [Metric.mem_sphere] using he⟩, by change (1:ℝ)/2 < ‖P e‖; rw [hp]; norm_num⟩

/-- If the projection has both a unit image and a nonzero kernel, every
sufficiently small *positive* length occurs on an open spherical patch. -/
theorem projection_small_mass (P : E →L[ℝ] F) (e j : E)
    (he : ‖e‖=1) (hj : ‖j‖=1) (hp : ‖P e‖=1) (hk : P j=0)
    {ε : ℝ} (hε : 0 < ε) :
    0 < σ.toSphere {u : Sphere E | 0 < ‖P (u:E)‖ ∧ ‖P (u:E)‖ < ε} := by
  apply IsOpen.measure_pos
  · change IsOpen ({u : Sphere E | 0 < ‖P (u:E)‖} ∩ {u : Sphere E | ‖P (u:E)‖ < ε})
    exact (isOpen_lt continuous_const (P.continuous.comp continuous_subtype_val).norm).inter
      (isOpen_lt (P.continuous.comp continuous_subtype_val).norm continuous_const)
  · let t := min (1/4:ℝ) (ε/4)
    have ht : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t ≤ 1/4 := min_le_left _ _
    have ht2 : t ≤ ε/4 := min_le_right _ _
    let v := j+t • e
    have H := norm_sub_le v (t • e)
    have H' : ‖v-t • e‖ = 1 := by simp [v,hj]
    rw [H',norm_smul,Real.norm_of_nonneg ht.le,he,mul_one] at H
    have hv : 0 < ‖v‖ := by linarith
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv.ne']
    have hvp : ‖P v‖ = t := by simp [v,hk,norm_smul,Real.norm_of_nonneg ht.le,hp]
    refine ⟨⟨‖v‖⁻¹ • v,by simpa [Metric.mem_sphere] using hu⟩,?_⟩
    change 0 < ‖P (‖v‖⁻¹ • v)‖ ∧ ‖P (‖v‖⁻¹ • v)‖ < ε
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),hvp,← div_eq_inv_mul]
    have hm : 0 ≤ ‖v‖-3/4 := by linarith
    have hh := mul_nonneg hε.le hm
    exact ⟨div_pos ht hv,(div_lt_iff₀ hv).2 (by nlinarith only [ht2,hh,hε])⟩

/-- Positive-measure strictness of the product spherical law follows directly
from the cone/Haar definition of surface measure, not a quoted density formula. -/
theorem spherical_product_event (P : E →L[ℝ] F) (e j : E)
    (he : ‖e‖=1) (hj : ‖j‖=1) (hp : ‖P e‖=1) (hk : P j=0)
    {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : 0 < y) :
    0 < (σ.toSphere.prod σ.toSphere)
      {z : Sphere E × Sphere E | 0 < ‖P (z.1:E)‖ ∧
        (r*‖P (z.2:E)‖)^2 < y*‖P (z.1:E)‖^2} := by
  let δ : ℝ := 1/2
  let ε := Real.sqrt y*δ/(r+1)
  have he' : 0 < ε := div_pos (mul_pos (Real.sqrt_pos.mpr hy) (by norm_num [δ])) (by linarith)
  have h1 := projection_large_mass σ P e he hp
  have h2 := projection_small_mass σ P e j he hj hp hk he'
  let A : Set (Sphere E) := {u | δ < ‖P (u:E)‖}
  let B : Set (Sphere E) := {u | 0 < ‖P (u:E)‖ ∧ ‖P (u:E)‖ < ε}
  have H : 0 < (σ.toSphere.prod σ.toSphere) (A ×ˢ B) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos h1.ne' h2.ne'
  apply H.trans_le
  apply measure_mono
  intro z hz
  change δ < ‖P (z.1:E)‖ ∧ (0 < ‖P (z.2:E)‖ ∧ ‖P (z.2:E)‖ < ε) at hz
  have hδ : 0 < δ := by norm_num [δ]
  have hε : (r+1)*ε = Real.sqrt y*δ := by dsimp [ε]; field_simp
  have hlt : r*‖P (z.2:E)‖ < Real.sqrt y*‖P (z.1:E)‖ := by
    calc
      _ < (r+1)*‖P (z.2:E)‖ := by linarith [hz.2.1]
      _ < (r+1)*ε := mul_lt_mul_of_pos_left hz.2.2 (by linarith)
      _ = Real.sqrt y*δ := hε
      _ < _ := mul_lt_mul_of_pos_left hz.1 (Real.sqrt_pos.mpr hy)
  refine ⟨hδ.trans hz.1,?_⟩
  have H' := (sq_lt_sq₀ (mul_nonneg hr (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr hlt
  simp only [mul_pow,Real.sq_sqrt hy.le] at H' ⊢
  exact H'

theorem mean3_bounds {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    0 ≤ mean3 s a ∧ mean3 s a ≤ s+a := by
  by_cases h : a ≤ s
  · rw [mean3, ite_eq_left h]
    constructor
    · positivity
    · by_cases h0 : s = 0
      · simp [h0,ha]
      · have hs' : 0 < 3*s := by positivity
        have hsq : a^2 ≤ a*(3*s) := by nlinarith only [mul_nonneg ha (show 0 ≤ 3*s-a from by linarith)]
        linarith [((div_le_iff₀ hs').2 hsq)]
  · rw [mean3, ite_eq_right h]
    constructor
    · positivity
    · have ha' : 0 < 3*a := by linarith
      have hsq : s^2 ≤ s*(3*a) := by nlinarith only [mul_nonneg hs (show 0 ≤ 3*a-s from by linarith)]
      linarith [((div_le_iff₀ ha').2 hsq)]

theorem spherical_projected_integrable (P : E →L[ℝ] F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Integrable (fun z : Sphere E × Sphere E => projected r ‖P (z.1:E)‖ ‖P (z.2:E)‖ t)
      (σ.toSphere.prod σ.toSphere) := by
  let f : Sphere E × Sphere E → ℝ := fun z => ‖P (z.1:E)‖
  let g : Sphere E × Sphere E → ℝ := fun z => ‖P (z.2:E)‖
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  let a : Sphere E × Sphere E → ℝ := fun z => Real.sqrt (t*f z^2)
  let s : Sphere E × Sphere E → ℝ := fun z => r*g z
  have ha : Continuous a := by unfold a; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  apply (integrable_const (μ := σ.toSphere.prod σ.toSphere) ((r+Real.sqrt t)*‖P‖)).mono'
  · have hm : Measurable (fun z => if a z ≤ s z then s z+(a z)^2/(3*s z)
      else a z+(s z)^2/(3*a z)) := Measurable.ite (measurableSet_le ha.measurable hs.measurable)
        (by fun_prop) (by fun_prop)
    exact hm.aestronglyMeasurable
  · filter_upwards with z
    have H := mean3_bounds (s:=s z) (a:=a z) (mul_nonneg hr (norm_nonneg _)) (Real.sqrt_nonneg _)
    change ‖mean3 (s z) (a z)‖ ≤ _
    rw [Real.norm_of_nonneg H.1]
    have h1 : f z ≤ ‖P‖ := by
      have hz : ‖(z.1:E)‖ = 1 := by simp
      simpa only [f,hz,mul_one] using P.le_opNorm (z.1:E)
    have h2 : g z ≤ ‖P‖ := by
      have hz : ‖(z.2:E)‖ = 1 := by simp
      simpa only [g,hz,mul_one] using P.le_opNorm (z.2:E)
    have H' : a z = Real.sqrt t*f z := by
      dsimp only [a]; rw [Real.sqrt_mul ht, Real.sqrt_sq (show 0 ≤ f z from norm_nonneg _)]
    calc
      _ ≤ s z + a z := H.2
      _ = r*g z + Real.sqrt t*f z := by rw [H']
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg t),
        mul_le_mul_of_nonneg_left h2 hr]

theorem spherical_projection_average_concave (P : E →L[ℝ] F) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ConcaveOn ℝ (Ici 0) (fun t => c*(∫ z : Sphere E × Sphere E,
      projected r ‖P (z.1:E)‖ ‖P (z.2:E)‖ t ∂σ.toSphere.prod σ.toSphere)) :=
  projection_average_concave (σ.toSphere.prod σ.toSphere) _ _
    (fun _z => norm_nonneg _) hr hc (fun _t ht => spherical_projected_integrable σ P hr ht)

theorem spherical_projection_average_strict (P : E →L[ℝ] F) (e j : E)
    (he : ‖e‖=1) (hj : ‖j‖=1) (hp : ‖P e‖=1) (hk : P j=0)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) :
    StrictConcaveOn ℝ (Ici 0) (fun t => c*(∫ z : Sphere E × Sphere E,
      projected r ‖P (z.1:E)‖ ‖P (z.2:E)‖ t ∂σ.toSphere.prod σ.toSphere)) :=
  projection_average_strict (σ.toSphere.prod σ.toSphere) _ _
    (fun _z => norm_nonneg _) hr hc (fun _t ht => spherical_projected_integrable σ P hr ht)
    (fun _y hy => spherical_product_event σ P e j he hj hp hk hr hy)

#print axioms spherical_projected_integrable
#print axioms spherical_projection_average_concave
#print axioms spherical_projection_average_strict

end GeometricSupport

#print axioms projection_small_mass
#print axioms spherical_product_event
end DistanceVariance.ProjectionBridge
#print axioms DistanceVariance.ProjectionBridge.projection_average_concave
#print axioms DistanceVariance.ProjectionBridge.projection_average_strict
#print axioms DistanceVariance.ProjectionBridge.positive_product_event
