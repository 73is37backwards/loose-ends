module

public import problems.steinerberger_sphere_sequence.lean.Support.MomentChord

@[expose] public section


noncomputable section
open Set MeasureTheory

namespace DistanceVariance

/-- Two-sided affine chord comparison for a concave profile on nonnegative radii squared. -/
theorem affine_chord_strict_outside {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Ici 0) f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c k : ℝ, (∀ t ∈ Icc a b, c+k*t ≤ f t) ∧
      (∀ t, 0 ≤ t → t ∉ Icc a b → f t < c+k*t) := by
  let k := (f b - f a)/(b-a)
  have heq : k*(b-a) = f b-f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  refine ⟨f a-k*a,k,?_,?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h|hl
    · subst t; linarith
    rcases eq_or_lt_of_le ht.2 with h|hr
    · subst t; nlinarith [heq]
    have h := hf.concaveOn.slope_anti_adjacent ha (ha.trans hab.le) hl hr
    have H := (div_le_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr hl)).mp h
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hab)).mp
    nlinarith only [H, congrArg (fun z : ℝ => z*(t-a)) heq]
  · intro t ht hnot
    by_cases h : t < a
    · have h' := hf.slope_anti_adjacent ht (ha.trans hab.le) h hab
      change k < (f a-f t)/(a-t) at h'
      have H := (lt_div_iff₀ (sub_pos.mpr h)).mp h'
      nlinarith only [H]
    · have hb : b < t := lt_of_not_ge (fun H => hnot ⟨le_of_not_gt h,H⟩)
      have h' := hf.slope_anti_adjacent ha ht hab hb
      change (f t-f b)/(t-b) < k at h'
      have H := (div_lt_iff₀ (sub_pos.mpr hb)).mp h'
      nlinarith only [H, heq]

/-- At fixed mass and moment, a band maximizes every concave profile of that moment.
The conclusion is an inequality of Lebesgue integrals, not a discrete proxy. -/
theorem band_maximizes_strict_profile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (S : Set X) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b)
    (f : ℝ → ℝ) (hf : StrictConcaveOn ℝ (Ici 0) f)
    (hS : MeasurableSet S) (hT : MeasurableSet (w ⁻¹' Icc a b))
    (hfin : μ S ≠ ⊤) (hmass : μ S = μ (w ⁻¹' Icc a b))
    (hwS : IntegrableOn w S μ) (hwT : IntegrableOn w (w ⁻¹' Icc a b) μ)
    (hmom : ∫ x in S, w x ∂μ = ∫ x in w ⁻¹' Icc a b, w x ∂μ)
    (hfS : IntegrableOn (fun x => f (w x)) S μ)
    (hfT : IntegrableOn (fun x => f (w x)) (w ⁻¹' Icc a b) μ)
    (hne : ¬ S =ᵐ[μ] (w ⁻¹' Icc a b)) :
    ∫ x in S, f (w x) ∂μ < ∫ x in w ⁻¹' Icc a b, f (w x) ∂μ := by
  classical
  let T := w ⁻¹' Icc a b
  obtain ⟨c,k,hin,hout⟩ := affine_chord_strict_outside hf ha hab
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
      exact sub_nonpos.mpr hh.le
    · have hh := hin (w x) hxt
      simp only [indicator_of_notMem hxs,indicator_of_mem hxt]
      exact sub_nonneg.mpr hh
    · simp [hxs,hxt]
  have hf1 := (integrable_indicator_iff hS |>.mpr hgS)
  have hf2 := (integrable_indicator_iff hT |>.mpr hgT)
  have hi : (∫ x, S.indicator g x ∂μ) < ∫ x, T.indicator g x ∂μ := by
    refine lt_of_le_of_ne (integral_mono hf1 hf2 hp) ?_
    intro heq
    have hae := (integral_eq_iff_of_ae_le hf1 hf2 (ae_of_all _ hp)).mp heq
    apply hne
    apply ae_eq_of_ae_subset_of_measure_ge _ hmass.ge hS.nullMeasurableSet (hmass ▸ hfin)
    filter_upwards [hae] with x hx
    intro hs
    by_contra ht
    have hh := hout (w x) (hw x) ht
    rw [indicator_of_mem hs, indicator_of_notMem ht] at hx
    exact (sub_neg.mpr hh).ne hx
  rw [integral_indicator hS,integral_indicator hT] at hi
  change (∫ x in S, f (w x)-L x ∂μ) < ∫ x in T, f (w x)-L x ∂μ at hi
  rw [integral_sub hfS hlS, integral_sub hfT hlT, hL] at hi
  linarith only [hi]

end DistanceVariance
#print axioms DistanceVariance.band_maximizes_strict_profile
