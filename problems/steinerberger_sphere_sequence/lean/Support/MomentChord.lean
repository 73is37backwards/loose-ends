module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open Set MeasureTheory

namespace DistanceVariance

/-- Two-sided affine chord comparison for a concave profile on nonnegative radii squared. -/
theorem affine_chord_sign {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c k : ℝ, (∀ t ∈ Icc a b, c+k*t ≤ f t) ∧
      (∀ t, 0 ≤ t → t ∉ Icc a b → f t ≤ c+k*t) := by
  let k := (f b - f a)/(b-a)
  have heq : k*(b-a) = f b-f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  refine ⟨f a-k*a,k,?_,?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h|hl
    · subst t; linarith
    rcases eq_or_lt_of_le ht.2 with h|hr
    · subst t; nlinarith [heq]
    have h := hf.slope_anti_adjacent ha (ha.trans hab.le) hl hr
    have H := (div_le_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr hl)).mp h
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hab)).mp
    nlinarith only [H, congrArg (fun z : ℝ => z*(t-a)) heq]
  · intro t ht hnot
    by_cases h : t < a
    · have h' := hf.slope_anti_adjacent ht (ha.trans hab.le) h hab
      change k ≤ (f a-f t)/(a-t) at h'
      have H := (le_div_iff₀ (sub_pos.mpr h)).mp h'
      nlinarith only [H]
    · have hb : b < t := lt_of_not_ge (fun H => hnot ⟨le_of_not_gt h,H⟩)
      have h' := hf.slope_anti_adjacent ha ht hab hb
      change (f t-f b)/(t-b) ≤ k at h'
      have H := (div_le_iff₀ (sub_pos.mpr hb)).mp h'
      nlinarith only [H, heq]

/-- At fixed mass and moment, a band maximizes every concave profile of that moment.
The conclusion is an inequality of Lebesgue integrals, not a discrete proxy. -/
theorem band_maximizes_concave_profile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (S : Set X) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Ici 0) f)
    (hS : MeasurableSet S) (hT : MeasurableSet (w ⁻¹' Icc a b))
    (hfin : μ S ≠ ⊤) (hmass : μ S = μ (w ⁻¹' Icc a b))
    (hwS : IntegrableOn w S μ) (hwT : IntegrableOn w (w ⁻¹' Icc a b) μ)
    (hmom : ∫ x in S, w x ∂μ = ∫ x in w ⁻¹' Icc a b, w x ∂μ)
    (hfS : IntegrableOn (fun x => f (w x)) S μ)
    (hfT : IntegrableOn (fun x => f (w x)) (w ⁻¹' Icc a b) μ) :
    ∫ x in S, f (w x) ∂μ ≤ ∫ x in w ⁻¹' Icc a b, f (w x) ∂μ := by
  classical
  let T := w ⁻¹' Icc a b
  obtain ⟨c,k,hin,hout⟩ := affine_chord_sign hf ha hab
  let L := fun x => c+k*w x
  have hcS : IntegrableOn (fun _ : X => c) S μ := integrableOn_const hfin
  have hcT : IntegrableOn (fun _ : X => c) T μ := integrableOn_const (hmass ▸ hfin)
  have hlS : IntegrableOn L S μ := hcS.add (hwS.const_mul k)
  have hlT : IntegrableOn L T μ := hcT.add (hwT.const_mul k)
  have hL : ∫ x in S, L x ∂μ = ∫ x in T, L x ∂μ := by
    dsimp [L]
    rw [integral_add hcS (hwS.const_mul k), integral_add hcT (hwT.const_mul k),
      integral_const_mul, integral_const_mul, setIntegral_const, setIntegral_const, hmom]
    simp [measureReal_def,hmass,T]
  let g := fun x => f (w x)-L x
  have hgS : IntegrableOn g S μ := hfS.sub hlS
  have hgT : IntegrableOn g T μ := hfT.sub hlT
  have hp : ∀ x, S.indicator g x ≤ T.indicator g x := by
    intro x
    by_cases hxs : x ∈ S <;> by_cases hxt : x ∈ T
    · simp [hxs,hxt]
    · have hh := hout (w x) (hw x) hxt
      simp only [indicator_of_mem hxs,indicator_of_notMem hxt]
      exact sub_nonpos.mpr hh
    · have hh := hin (w x) hxt
      simp only [indicator_of_notMem hxs,indicator_of_mem hxt]
      exact sub_nonneg.mpr hh
    · simp [hxs,hxt]
  have hi := integral_mono (integrable_indicator_iff hS |>.mpr hgS)
    (integrable_indicator_iff hT |>.mpr hgT) hp
  rw [integral_indicator hS,integral_indicator hT] at hi
  change (∫ x in S, f (w x)-L x ∂μ) ≤ ∫ x in T, f (w x)-L x ∂μ at hi
  rw [integral_sub hfS hlS, integral_sub hfT hlT, hL] at hi
  linarith only [hi]

end DistanceVariance

#print axioms DistanceVariance.affine_chord_sign
#print axioms DistanceVariance.band_maximizes_concave_profile

namespace DistanceVariance
open Set MeasureTheory

/-- Raw pair-distance integral; divide by the squared common mass to obtain the
mean distance for a uniform probability density. -/
noncomputable def pairDistance {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (S T : Set X) : ℝ :=
  ∫ x in S, ∫ y in T, dist x y ∂μ ∂μ

/-- Geometric specialization with actual squared norm, radial band, and actual pair
energy. Conditional only on the indicated negative-type bound and on the
concavity/radial form of the shell's distance potential; those inputs are not
established in this file. -/
theorem matched_band_mean_distance {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    (μ : Measure X) (S T : Set X) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hband : T = {x : X | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b})
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hfin : μ S ≠ ⊤) (hmass : μ S = μ T)
    (hwS : IntegrableOn (fun x : X => ‖x‖^2) S μ)
    (hwT : IntegrableOn (fun x : X => ‖x‖^2) T μ)
    (hmom : ∫ x in S, ‖x‖^2 ∂μ = ∫ x in T, ‖x‖^2 ∂μ)
    (F : ℝ → ℝ) (hc : ConcaveOn ℝ (Ici 0) F)
    (hprofile : ∀ x : X, F (‖x‖^2) = ∫ y in T, dist x y ∂μ)
    (hfS : IntegrableOn (fun x : X => F (‖x‖^2)) S μ)
    (hfT : IntegrableOn (fun x : X => F (‖x‖^2)) T μ)
    (hnegative : pairDistance μ S S + pairDistance μ T T ≤ 2 * pairDistance μ S T) :
    pairDistance μ S S ≤ pairDistance μ T T := by
  have eqT : (fun x : X => ‖x‖^2) ⁻¹' Icc a b = T := hband.symm
  have h := band_maximizes_concave_profile μ (fun x : X => ‖x‖^2) (fun x => sq_nonneg _) S a b
    ha hab F hc hS (eqT ▸ hT) hfin (eqT ▸ hmass) hwS (eqT ▸ hwT) (eqT ▸ hmom) hfS (eqT ▸ hfT)
  rw [eqT] at h
  simp_rw [hprofile] at h
  change pairDistance μ S T ≤ pairDistance μ T T at h
  linarith

end DistanceVariance

#print axioms DistanceVariance.matched_band_mean_distance
