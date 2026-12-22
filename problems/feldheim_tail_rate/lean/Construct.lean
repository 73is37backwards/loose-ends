module

public import problems.feldheim_tail_rate.lean.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

/-! # A law whose crossing ratio is eventually below a prescribed rate -/

namespace FeldheimRate

/-! ## The hazard rate built from `φ` -/

/-- The kernel `64 / φ(max u z₀)²`. -/
noncomputable def construct_k (φ : ℝ → ℝ) (z₀ u : ℝ) : ℝ := 64 / φ (max u z₀) ^ 2

/-- The integral of the kernel over `(z, ∞)`. -/
noncomputable def construct_g (φ : ℝ → ℝ) (z₀ z : ℝ) : ℝ := ∫ u in Ioi z, construct_k φ z₀ u

/-- The hazard rate. -/
noncomputable def construct_v (φ : ℝ → ℝ) (z₀ z : ℝ) : ℝ := (construct_g φ z₀ z)⁻¹

lemma construct_exists_large {φ : ℝ → ℝ} (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) : ∃ z₀, 1 ≤ z₀ ∧ 4 ≤ φ z₀ := by
  by_contra h
  push Not at h
  have h16 : IntegrableOn (fun _ : ℝ => (1 / 16 : ℝ)) (Ioi 1) := by
    refine Integrable.mono' hint aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have h4 := h x (le_of_lt hx)
    have h0 := hpos x
    rw [Real.norm_of_nonneg (by norm_num)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [integrableOn_const_iff] at h16
  simp at h16

section Kernel

variable {φ : ℝ → ℝ} {z₀ : ℝ}

lemma construct_k_pos (hpos : ∀ z, 0 < φ z) (u : ℝ) : 0 < construct_k φ z₀ u :=
  div_pos (by norm_num) (pow_pos (hpos _) 2)

lemma construct_k_antitone (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z) :
    Antitone (construct_k φ z₀) := by
  intro a b hab
  have h0 := hpos (max a z₀)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ h0.le (hφ (max_le_max_right z₀ hab)) 2)

lemma construct_k_integrable (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) (a : ℝ) :
    IntegrableOn (construct_k φ z₀) (Ioi a) := by
  have h1 : IntegrableOn (construct_k φ z₀) (Ioi z₀) := by
    refine IntegrableOn.congr_fun
      (Integrable.const_mul (hint.mono_set (Ioi_subset_Ioi hz₀)) 64) (fun u hu => ?_)
      measurableSet_Ioi
    simp only [construct_k, max_eq_left (le_of_lt (show z₀ < u from hu))]
    ring
  have h2 : IntegrableOn (construct_k φ z₀) (Icc a z₀) :=
    (construct_k_antitone hφ hpos).antitoneOn _ |>.integrableOn_isCompact isCompact_Icc
  refine (h2.union h1).mono_set fun x (hx : a < x) => ?_
  rcases le_or_gt x z₀ with h | h
  · exact Or.inl ⟨hx.le, h⟩
  · exact Or.inr h

lemma construct_g_sub (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) (a b : ℝ) :
    construct_g φ z₀ a - construct_g φ z₀ b = ∫ u in a..b, construct_k φ z₀ u :=
  intervalIntegral.integral_Ioi_sub_Ioi' (construct_k_integrable hφ hpos hint hz₀ a)
    (construct_k_integrable hφ hpos hint hz₀ b)

lemma construct_g_pos (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) (z : ℝ) :
    0 < construct_g φ z₀ z := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun u => (construct_k_pos hpos u).le)
    (construct_k_integrable hφ hpos hint hz₀ z)).2 ?_
  have : Function.support (construct_k φ z₀) = univ :=
    eq_univ_of_forall fun u => (construct_k_pos hpos u).ne'
  simp [this]

lemma construct_g_antitone (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) :
    Antitone (construct_g φ z₀) := by
  intro a b hab
  have h := construct_g_sub hφ hpos hint hz₀ a b
  have : 0 ≤ ∫ u in a..b, construct_k φ z₀ u :=
    intervalIntegral.integral_nonneg hab fun u _ => (construct_k_pos hpos u).le
  linarith

lemma construct_g_continuous (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) :
    Continuous (construct_g φ z₀) := by
  have h : construct_g φ z₀ =
      fun z => construct_g φ z₀ 0 - ∫ u in (0 : ℝ)..z, construct_k φ z₀ u := by
    funext z
    have := construct_g_sub hφ hpos hint hz₀ 0 z
    linarith
  rw [h]
  exact continuous_const.sub (intervalIntegral.continuous_primitive
    (fun _ _ => (construct_k_antitone hφ hpos).intervalIntegrable) 0)

lemma construct_v_pos (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) (z : ℝ) :
    0 < construct_v φ z₀ z :=
  inv_pos.2 (construct_g_pos hφ hpos hint hz₀ z)

lemma construct_v_monotone (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) :
    Monotone (construct_v φ z₀) := fun _ b hab =>
  inv_anti₀ (construct_g_pos hφ hpos hint hz₀ b) (construct_g_antitone hφ hpos hint hz₀ hab)

lemma construct_v_continuous (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) :
    Continuous (construct_v φ z₀) :=
  (construct_g_continuous hφ hpos hint hz₀).inv₀ fun z => (construct_g_pos hφ hpos hint hz₀ z).ne'

/-- The increment estimate for the hazard rate. -/
lemma construct_v_increment (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (hz₀ : 1 ≤ z₀) {z τ : ℝ}
    (hz : z₀ ≤ z) (hτ : 0 ≤ τ) :
    64 / φ z ^ 2 * τ * (construct_v φ z₀ z * construct_v φ z₀ (z - τ)) ≤
      construct_v φ z₀ z - construct_v φ z₀ (z - τ) := by
  have hg1 := construct_g_pos hφ hpos hint hz₀ z
  have hg2 := construct_g_pos hφ hpos hint hz₀ (z - τ)
  have hk : 64 / φ z ^ 2 * τ ≤ construct_g φ z₀ (z - τ) - construct_g φ z₀ z := by
    rw [construct_g_sub hφ hpos hint hz₀]
    have hmono : ∫ _ in (z - τ)..z, 64 / φ z ^ 2 ≤ ∫ u in (z - τ)..z, construct_k φ z₀ u := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (construct_k_antitone hφ hpos).intervalIntegrable fun u hu => ?_
      have h0 := hpos (max u z₀)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ h0.le (hφ (max_le hu.2 hz)) 2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, mul_comm] at hmono
    exact hmono
  have heq : construct_v φ z₀ z - construct_v φ z₀ (z - τ) =
      (construct_g φ z₀ (z - τ) - construct_g φ z₀ z) *
        (construct_v φ z₀ z * construct_v φ z₀ (z - τ)) := by
    unfold construct_v
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right hk
    (mul_nonneg (inv_nonneg.2 hg1.le) (inv_nonneg.2 hg2.le))

end Kernel

/-! ## The law with a given continuous hazard rate -/

/-- The cumulative hazard. -/
noncomputable def construct_H (v : ℝ → ℝ) (z : ℝ) : ℝ := ∫ x in (0 : ℝ)..z, v x

/-- The density. -/
noncomputable def construct_f (v : ℝ → ℝ) (x : ℝ) : ℝ := v x * Real.exp (-construct_H v x)

/-- The law. -/
noncomputable def construct_μ (v : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (construct_f v x)

section Law

variable {v : ℝ → ℝ}

lemma construct_H_deriv (hv : Continuous v) (z : ℝ) : HasDerivAt (construct_H v) (v z) z :=
  (hv.integral_hasStrictDerivAt 0 z).hasDerivAt

lemma construct_H_continuous (hv : Continuous v) : Continuous (construct_H v) :=
  continuous_iff_continuousAt.2 fun z => (construct_H_deriv hv z).continuousAt

lemma construct_f_continuous (hv : Continuous v) : Continuous (construct_f v) :=
  hv.mul (construct_H_continuous hv).neg.rexp

lemma construct_H_lower (hv : Continuous v) (hm : Monotone v) {z : ℝ} (hz : 0 ≤ z) :
    v 0 * z ≤ construct_H v z := by
  have h : ∫ _ in (0 : ℝ)..z, v 0 ≤ ∫ x in (0 : ℝ)..z, v x :=
    intervalIntegral.integral_mono_on hz intervalIntegrable_const (hv.intervalIntegrable _ _)
      fun x hx => hm hx.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h
  exact h

lemma construct_H_tendsto (hv : Continuous v) (hm : Monotone v) (h0 : 0 < v 0) :
    Tendsto (construct_H v) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop h0)
  filter_upwards [eventually_ge_atTop 0] with z hz
  exact construct_H_lower hv hm hz

lemma construct_exp_deriv (hv : Continuous v) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => -(c⁻¹ * Real.exp (-(c * construct_H v y))))
      (v x * Real.exp (-(c * construct_H v x))) x := by
  refine ((((construct_H_deriv hv x).const_mul c).neg.exp).const_mul c⁻¹).neg.congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp

lemma construct_exp_tendsto (hv : Continuous v) (hm : Monotone v) (h0 : 0 < v 0) {c : ℝ}
    (hc : 0 < c) :
    Tendsto (fun y => -(c⁻¹ * Real.exp (-(c * construct_H v y)))) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((construct_H_tendsto hv hm h0).const_mul_atTop hc)).const_mul c⁻¹ |>.neg
  simpa [Function.comp_def] using h

lemma construct_f_nonneg (hp : ∀ x, 0 < v x) (x : ℝ) : 0 ≤ construct_f v x :=
  mul_nonneg (hp x).le (Real.exp_pos _).le

lemma construct_f_integral (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) (z : ℝ) :
    IntegrableOn (construct_f v) (Ioi z) ∧
      ∫ x in Ioi z, construct_f v x = Real.exp (-construct_H v z) := by
  have hd : ∀ x ∈ Ici z, HasDerivAt (fun y => -((1 : ℝ)⁻¹ * Real.exp (-(1 * construct_H v y))))
      (construct_f v x) x := fun x _ => by
    simpa [construct_f] using construct_exp_deriv hv one_ne_zero x
  have ht := construct_exp_tendsto hv hm (hp 0) one_pos
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => construct_f_nonneg hp x) ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => construct_f_nonneg hp x) ht]
  simp

lemma construct_μ_apply {s : Set ℝ} (hs : MeasurableSet s) :
    construct_μ v s = ∫⁻ x in s ∩ Ioi 0, ENNReal.ofReal (construct_f v x) := by
  rw [construct_μ, withDensity_apply _ hs, Measure.restrict_restrict hs]

lemma construct_μ_Ici (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) {z : ℝ}
    (hz : 0 ≤ z) : construct_μ v (Ici z) = ENNReal.ofReal (Real.exp (-construct_H v z)) := by
  have hae : (Ici z ∩ Ioi 0 : Set ℝ) =ᵐ[volume] Ioi z := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [Measure.ae_ne volume z] with x hx
    exact ⟨fun h => lt_of_le_of_ne h.1 hx.symm,
      fun (h : z < x) => ⟨le_of_lt h, lt_of_le_of_lt hz h⟩⟩
  obtain ⟨hi, he⟩ := construct_f_integral hv hm hp z
  rw [construct_μ_apply measurableSet_Ici, setLIntegral_congr hae,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (construct_f_nonneg hp)), he]

lemma construct_tail (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) {z : ℝ}
    (hz : 0 ≤ z) : tail (construct_μ v) z = Real.exp (-construct_H v z) := by
  rw [tail, measureReal_def, construct_μ_Ici hv hm hp hz,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma construct_prob (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) :
    IsProbabilityMeasure (construct_μ v) := by
  constructor
  have h : construct_μ v univ = construct_μ v (Ici 0) := by
    rw [construct_μ_apply MeasurableSet.univ, construct_μ_apply measurableSet_Ici, univ_inter,
      inter_eq_right.2 Ioi_subset_Ici_self]
  rw [h, construct_μ_Ici hv hm hp le_rfl]
  simp [construct_H]

lemma construct_ac : construct_μ v ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

lemma construct_Iio : construct_μ v (Iio 0) = 0 := by
  rw [construct_μ_apply measurableSet_Iio]
  have : (Iio 0 ∩ Ioi 0 : Set ℝ) = ∅ :=
    eq_empty_of_forall_notMem fun x hx => lt_asymm (show x < 0 from hx.1) hx.2
  simp [this]

lemma construct_tail_pos (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) (z : ℝ) :
    0 < tail (construct_μ v) z := by
  have := construct_prob hv hm hp
  have h : tail (construct_μ v) (max z 0) ≤ tail (construct_μ v) z :=
    measureReal_mono (Ici_subset_Ici.2 (le_max_left _ _))
  rw [construct_tail hv hm hp (le_max_right _ _)] at h
  exact (Real.exp_pos _).trans_le h

lemma construct_exp_moment (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) :
    Integrable (fun x => Real.exp (v 0 / 2 * x)) (construct_μ v) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hi : IntegrableOn (fun x => v x * Real.exp (-(1 / 2 * construct_H v x))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => construct_exp_deriv hv h2.ne' x)
      (fun x _ => mul_nonneg (hp x).le (Real.exp_pos _).le)
      (construct_exp_tendsto hv hm (hp 0) h2)
  rw [construct_μ, integrable_withDensity_iff
    (construct_f_continuous hv).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine Integrable.mono' hi ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
  · have := construct_f_continuous hv
    simp only [ENNReal.toReal_ofReal (construct_f_nonneg hp _)]
    exact (by fun_prop : Continuous fun x => Real.exp (v 0 / 2 * x) * construct_f v x)
      |>.aestronglyMeasurable
  · rw [ENNReal.toReal_ofReal (construct_f_nonneg hp _),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (construct_f_nonneg hp _)),
      construct_f, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hp x).le
    have := construct_H_lower hv hm (le_of_lt hx)
    linarith

/-! ## Estimating numerator and denominator -/

lemma construct_den (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) {z : ℝ}
    (hz : 0 ≤ z) : den (construct_μ v) z = Real.exp (-construct_H v z) ^ 2 := by
  have := construct_prob hv hm hp
  have hs : {p : ℝ × ℝ | 2 * z ≤ p.1 + p.2 ∧ z ≤ min p.1 p.2} = Ici z ×ˢ Ici z := by
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_Ici, le_min_iff]
    exact ⟨fun h => h.2, fun h => ⟨by linarith [h.1, h.2], h⟩⟩
  rw [den, hs, measureReal_prod_prod, ← tail, construct_tail hv hm hp hz, sq]

lemma construct_half (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) {z : ℝ}
    (hz : 0 ≤ z) :
    ((construct_μ v).prod (construct_μ v)) {p : ℝ × ℝ | p.1 ≤ z ∧ 2 * z ≤ p.1 + p.2} =
      ENNReal.ofReal
        (∫ x in (0 : ℝ)..z, construct_f v x * Real.exp (-construct_H v (2 * z - x))) := by
  have := construct_prob hv hm hp
  have hA : MeasurableSet {p : ℝ × ℝ | p.1 ≤ z ∧ 2 * z ≤ p.1 + p.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
  have hsec : ∀ x, construct_μ v (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ≤ z ∧ 2 * z ≤ p.1 + p.2}) =
      (Iic z).indicator
        (fun x => ENNReal.ofReal (Real.exp (-construct_H v (2 * z - x)))) x := by
    intro x
    by_cases hx : x ≤ z
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ≤ z ∧ 2 * z ≤ p.1 + p.2} = Ici (2 * z - x) := by
        ext y
        simp [hx, add_comm]
      rw [this, indicator_of_mem (show x ∈ Iic z from hx),
        construct_μ_Ici hv hm hp (by linarith)]
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ≤ z ∧ 2 * z ≤ p.1 + p.2} = ∅ := by
        ext y
        simp [hx]
      rw [this, indicator_of_notMem (show x ∉ Iic z from hx), measure_empty]
  have hH := construct_H_continuous hv
  have hf := construct_f_continuous hv
  have hc : Continuous fun x => construct_f v x * Real.exp (-construct_H v (2 * z - x)) := by
    fun_prop
  rw [Measure.prod_apply hA]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Iic, construct_μ,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hf.measurable.ennreal_ofReal
      (by fun_prop) measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    intervalIntegral.integral_of_le hz,
    ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun x => mul_nonneg (construct_f_nonneg hp x) (Real.exp_pos _).le)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (construct_f_nonneg hp x)]

lemma construct_num (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) {z : ℝ}
    (hz : 0 ≤ z) :
    num (construct_μ v) z ≤
      2 * ∫ x in (0 : ℝ)..z, construct_f v x * Real.exp (-construct_H v (2 * z - x)) := by
  have := construct_prob hv hm hp
  set A : Set (ℝ × ℝ) := {p | p.1 ≤ z ∧ 2 * z ≤ p.1 + p.2} with hAdef
  set I := ∫ x in (0 : ℝ)..z, construct_f v x * Real.exp (-construct_H v (2 * z - x)) with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hz fun x _ =>
    mul_nonneg (construct_f_nonneg hp x) (Real.exp_pos _).le
  have hA : ((construct_μ v).prod (construct_μ v)).real A = I := by
    rw [measureReal_def, hAdef, construct_half hv hm hp hz, ← hI, ENNReal.toReal_ofReal hI0]
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
  have hB : ((construct_μ v).prod (construct_μ v)).real (Prod.swap ⁻¹' A) = I := by
    rw [← hA, measureReal_def, measureReal_def,
      Measure.measurePreserving_swap.measure_preimage hAm.nullMeasurableSet]
  have hsub : {p : ℝ × ℝ | 2 * z ≤ p.1 + p.2 ∧ min p.1 p.2 ≤ z} ⊆ A ∪ Prod.swap ⁻¹' A := by
    rintro p ⟨h1, h2⟩
    rcases min_le_iff.1 h2 with h | h
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, by simpa [add_comm] using h1⟩
  calc num (construct_μ v) z
      ≤ ((construct_μ v).prod (construct_μ v)).real (A ∪ Prod.swap ⁻¹' A) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ = 2 * I := by rw [hA, hB, two_mul]

lemma construct_ratio_le (hv : Continuous v) (hm : Monotone v) (hp : ∀ x, 0 < v x) {z : ℝ}
    (hz : 0 ≤ z) :
    ratio (construct_μ v) z ≤ 2 * ∫ t in (0 : ℝ)..z, v (z - t) *
      Real.exp (-(construct_H v (z + t) + construct_H v (z - t) - 2 * construct_H v z)) := by
  rw [ratio, construct_den hv hm hp hz, div_le_iff₀ (by positivity)]
  refine (construct_num hv hm hp hz).trans_eq ?_
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := z)
    (fun x => construct_f v x * Real.exp (-construct_H v (2 * z - x))) z
  rw [sub_self, sub_zero] at hsub
  rw [← hsub, mul_assoc, ← intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h2 : 2 * z - (z - t) = z + t := by ring
  simp only [construct_f, h2]
  rw [sq, ← Real.exp_add, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end Law

/-! ## The integral estimate -/

lemma construct_integral_bound {v : ℝ → ℝ} (hv : Continuous v) (hm : Monotone v)
    (hp : ∀ x, 0 < v x) {z p : ℝ} (hz : 0 ≤ z) (hpz : 4 ≤ p)
    (hinc : ∀ τ, 0 ≤ τ → 64 / p ^ 2 * τ * (v z * v (z - τ)) ≤ v z - v (z - τ)) :
    2 * ∫ t in (0 : ℝ)..z, v (z - t) *
      Real.exp (-(construct_H v (z + t) + construct_H v (z - t) - 2 * construct_H v z)) ≤ p := by
  set D : ℝ → ℝ := fun t =>
    construct_H v (z + t) + construct_H v (z - t) - 2 * construct_H v z with hD
  have hDd : ∀ t, HasDerivAt D (v (z + t) - v (z - t)) t := by
    intro t
    have h1 := (construct_H_deriv hv (z + t)).comp_const_add z t
    have h2 := (construct_H_deriv hv (z - t)).comp_const_sub z t
    exact ((h1.add h2).sub_const _).congr_deriv (by ring)
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun t => (hDd t).continuousAt
  have hD0 : D 0 = 0 := by simp only [hD, add_zero, sub_zero]; ring
  have hD' : Continuous fun t => v (z + t) - v (z - t) := by fun_prop
  have hDint : ∀ t, ∫ τ in (0 : ℝ)..t, (v (z + τ) - v (z - τ)) = D t := fun t => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDd x)
      (hD'.intervalIntegrable _ _), hD0, sub_zero]
  set a := v z with ha
  have ha0 : 0 < a := hp z
  have hp0 : 0 < p := by linarith
  set b := 16 * a ^ 2 / p ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hpt : ∀ t ∈ Icc 0 z, v (z - t) * Real.exp (-D t) ≤
      a * Real.exp (-b * t ^ 2) + (v (z + t) - v (z - t)) * Real.exp (-D t) := by
    intro t ht
    have hmono : a ≤ v (z + t) := hm (by linarith [ht.1])
    have hle : v (z - t) ≤ a := hm (by linarith [ht.1])
    rcases le_or_gt (a / 2) (v (z - t)) with h | h
    · have hquad : b * t ^ 2 ≤ D t := by
        have hint : ∫ τ in (0 : ℝ)..t, 2 * b * τ ≤
            ∫ τ in (0 : ℝ)..t, (v (z + τ) - v (z - τ)) := by
          refine intervalIntegral.integral_mono_on ht.1
            ((continuous_const.mul continuous_id).intervalIntegrable _ _)
            (hD'.intervalIntegrable _ _) fun τ hτ => ?_
          have h1 : a / 2 ≤ v (z - τ) := h.trans (hm (by linarith [hτ.2]))
          have h2 : a ≤ v (z + τ) := hm (by linarith [hτ.1])
          have h3 : 64 / p ^ 2 * τ * (a * (a / 2)) ≤ 64 / p ^ 2 * τ * (a * v (z - τ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ha0.le)
              (mul_nonneg (by positivity) hτ.1)
          have h4 : 64 / p ^ 2 * τ * (a * (a / 2)) = 2 * b * τ := by
            rw [hb]; ring
          have h5 := hinc τ hτ.1
          linarith
        rw [hDint, intervalIntegral.integral_const_mul, integral_id] at hint
        linarith
      have h1 : v (z - t) * Real.exp (-D t) ≤ a * Real.exp (-b * t ^ 2) :=
        mul_le_mul hle (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le ha0.le
      have h2 : 0 ≤ (v (z + t) - v (z - t)) * Real.exp (-D t) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    · have h1 : v (z - t) * Real.exp (-D t) ≤ (v (z + t) - v (z - t)) * Real.exp (-D t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have h2 : 0 ≤ a * Real.exp (-b * t ^ 2) := mul_nonneg ha0.le (Real.exp_pos _).le
      linarith
  have hc1 : Continuous fun t => a * Real.exp (-b * t ^ 2) := by fun_prop
  have hc2 : Continuous fun t => (v (z + t) - v (z - t)) * Real.exp (-D t) :=
    hD'.mul hDc.neg.rexp
  have hc0 : Continuous fun t => v (z - t) * Real.exp (-D t) :=
    (hv.comp (continuous_const.sub continuous_id)).mul hDc.neg.rexp
  have hgauss : ∫ t in (0 : ℝ)..z, a * Real.exp (-b * t ^ 2) ≤ p / 4 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hz]
    have h1 : ∫ t in Ioc 0 z, Real.exp (-b * t ^ 2) ≤ ∫ t in Ioi 0, Real.exp (-b * t ^ 2) :=
      setIntegral_mono_set (integrable_exp_neg_mul_sq hb0).integrableOn
        (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ Ioc_subset_Ioi_self)
    rw [integral_gaussian_Ioi] at h1
    have h2 : Real.sqrt (Real.pi / b) ≤ p / (2 * a) := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hb0]
      have : (p / (2 * a)) ^ 2 * b = 4 := by
        rw [hb]; field_simp; ring
      rw [this]
      exact Real.pi_le_four
    calc a * ∫ t in Ioc 0 z, Real.exp (-b * t ^ 2)
        ≤ a * (p / (2 * a) / 2) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
      _ = p / 4 := by field_simp; ring
  have hexact : ∫ t in (0 : ℝ)..z, (v (z + t) - v (z - t)) * Real.exp (-D t) ≤ 1 := by
    have hd : ∀ t ∈ uIcc 0 z, HasDerivAt (fun s => -Real.exp (-D s))
        ((v (z + t) - v (z - t)) * Real.exp (-D t)) t := fun t _ =>
      (hDd t).neg.exp.neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable _ _), hD0,
      neg_zero, Real.exp_zero]
    linarith [Real.exp_pos (-D z)]
  have hmain : ∫ t in (0 : ℝ)..z, v (z - t) * Real.exp (-D t) ≤ p / 4 + 1 := by
    refine (intervalIntegral.integral_mono_on hz (hc0.intervalIntegrable _ _)
      ((hc1.add hc2).intervalIntegrable _ _) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    exact add_le_add hgauss hexact
  change 2 * ∫ t in (0 : ℝ)..z, v (z - t) * Real.exp (-D t) ≤ p
  linarith

/-! ## The theorem -/

theorem exists_law_of_integrable {φ : ℝ → ℝ} (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (hint : IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ ≪ volume ∧ μ (Iio 0) = 0 ∧
      (∀ z, 0 < tail μ z) ∧ (∃ δ > 0, Integrable (fun x => Real.exp (δ * x)) μ) ∧
      ∀ᶠ z in atTop, ratio μ z ≤ φ z := by
  obtain ⟨z₀, hz₀, h4⟩ := construct_exists_large hpos hint
  have hv := construct_v_continuous hφ hpos hint hz₀
  have hm := construct_v_monotone hφ hpos hint hz₀
  have hp := construct_v_pos hφ hpos hint hz₀
  refine ⟨construct_μ (construct_v φ z₀), construct_prob hv hm hp, construct_ac, construct_Iio,
    construct_tail_pos hv hm hp,
    ⟨construct_v φ z₀ 0 / 2, half_pos (hp 0), construct_exp_moment hv hm hp⟩, ?_⟩
  filter_upwards [eventually_ge_atTop z₀] with z hz
  have hz0 : 0 ≤ z := by linarith
  exact (construct_ratio_le hv hm hp hz0).trans
    (construct_integral_bound hv hm hp hz0 (h4.trans (hφ hz))
      fun τ hτ => construct_v_increment hφ hpos hint hz₀ hz hτ)

end FeldheimRate
