module

public import problems.homogeneous_finite_sections.lean.Basic

/-!
# The Schur test and duality for `opNorm`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HomogeneousSections

variable {p q : ℝ} {I J : Set ℝ} {K : ℝ → ℝ → ℝ}

private lemma measurable_ker (hK : Measurable (Function.uncurry K)) :
    Measurable fun z : ℝ × ℝ => ENNReal.ofReal (K z.1 z.2) :=
  hK.ennreal_ofReal

private lemma measurable_apply (I : Set ℝ) (hK : Measurable (Function.uncurry K))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x => ∫⁻ y in I, ENNReal.ofReal (K x y) * f y :=
  Measurable.lintegral_prod_right' (ν := volume.restrict I)
    ((measurable_ker hK).mul (hf.comp measurable_snd))

private lemma schur_holder (hpq : p.HolderConjugate q) (hI : MeasurableSet I)
    {k f w : ℝ → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f) (hw : Measurable w)
    (hw0 : ∀ y ∈ I, w y ≠ 0 ∧ w y ≠ ∞) :
    (∫⁻ y in I, k y * f y) ^ p
      ≤ (∫⁻ y in I, k y * (f y ^ p * w y ^ (1 - p))) * (∫⁻ y in I, k y * w y) ^ (p - 1) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hip : 0 ≤ 1 / p := by positivity
  have hiq : 0 ≤ 1 / q := by positivity
  have hsum : 1 / p + 1 / q = 1 := by
    rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
  have hqp : 1 / q * p = p - 1 := by
    have h := congrArg (· * p) hsum
    simp only [add_mul, one_div_mul_cancel hp0.ne', one_mul] at h
    linarith
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) hpq
    (f := fun y => k y ^ (1 / p) * f y * w y ^ (-(1 / q)))
    (g := fun y => k y ^ (1 / q) * w y ^ (1 / q))
    (by fun_prop) (by fun_prop)
  have e1 : ∫⁻ y in I, ((fun y => k y ^ (1 / p) * f y * w y ^ (-(1 / q)))
        * fun y => k y ^ (1 / q) * w y ^ (1 / q)) y
      = ∫⁻ y in I, k y * f y := by
    refine setLIntegral_congr_fun hI fun y hy => ?_
    have hk1 : k y ^ (1 / p) * k y ^ (1 / q) = k y := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hip hiq, hsum, ENNReal.rpow_one]
    have hw1 : w y ^ (-(1 / q)) * w y ^ (1 / q) = 1 := by
      rw [← ENNReal.rpow_add _ _ (hw0 y hy).1 (hw0 y hy).2, neg_add_cancel, ENNReal.rpow_zero]
    simp only [Pi.mul_apply]
    calc _ = (k y ^ (1 / p) * k y ^ (1 / q)) * f y * (w y ^ (-(1 / q)) * w y ^ (1 / q)) := by
          ring
      _ = _ := by rw [hk1, hw1, mul_one]
  have e2 : ∫⁻ y in I, (k y ^ (1 / p) * f y * w y ^ (-(1 / q))) ^ p
      = ∫⁻ y in I, k y * (f y ^ p * w y ^ (1 - p)) := by
    refine lintegral_congr fun y => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, neg_mul, hqp, neg_sub,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_assoc]
  have e3 : ∫⁻ y in I, (k y ^ (1 / q) * w y ^ (1 / q)) ^ q = ∫⁻ y in I, k y * w y := by
    refine lintegral_congr fun y => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.rpow_one]
  rw [e1, e2, e3] at key
  refine (ENNReal.rpow_le_rpow key hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hqp]

/-- The Schur test: positive test functions `f₀`, `g₀` bound the operator norm. -/
theorem opNorm_le_of_schur (hpq : p.HolderConjugate q) (hI : MeasurableSet I)
    (hK : Measurable (Function.uncurry K)) {f₀ g₀ : ℝ → ℝ} (hf : Measurable f₀)
    (hg : Measurable g₀) (hf0 : ∀ x ∈ I, 0 < f₀ x) (hg0 : ∀ x ∈ I, 0 < g₀ x) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (h1 : ∀ x ∈ I, ∫⁻ y in I, ENNReal.ofReal (K x y) * ENNReal.ofReal (f₀ y)
      ≤ ENNReal.ofReal (α * g₀ x ^ (q - 1)))
    (h2 : ∀ y ∈ I, ∫⁻ x in I, ENNReal.ofReal (K x y) * ENNReal.ofReal (g₀ x)
      ≤ ENNReal.ofReal (β * f₀ y ^ (p - 1))) :
    opNorm p I K ≤ ENNReal.ofReal (α ^ (1 / q) * β ^ (1 / p)) := by
  refine sInf_le fun f hfm => ?_
  have hp0 : 0 < p := hpq.pos
  have hp1 : 0 < p - 1 := hpq.sub_one_pos
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hqp : (q - 1) * (p - 1) = 1 := by
    linear_combination hpq.mul_eq_add
  set w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (f₀ y) with hw
  set v : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g₀ x) with hv
  have hwm : Measurable w := hf.ennreal_ofReal
  have hvm : Measurable v := hg.ennreal_ofReal
  have hw0 : ∀ y ∈ I, w y ≠ 0 ∧ w y ≠ ∞ := fun y hy =>
    ⟨(ENNReal.ofReal_pos.2 (hf0 y hy)).ne', ENNReal.ofReal_ne_top⟩
  set d : ℝ → ℝ≥0∞ := fun y => f y ^ p * w y ^ (1 - p) with hd
  have hdm : Measurable d := by fun_prop
  have hkx : ∀ x, Measurable fun y => ENNReal.ofReal (K x y) := fun x =>
    (measurable_ker hK).comp measurable_prodMk_left
  have hky : ∀ y, Measurable fun x => ENNReal.ofReal (K x y) := fun y =>
    (measurable_ker hK).comp measurable_prodMk_right
  have hpt : ∀ x ∈ I, (∫⁻ y in I, ENNReal.ofReal (K x y) * f y) ^ p
      ≤ ENNReal.ofReal α ^ (p - 1) * (v x * ∫⁻ y in I, ENNReal.ofReal (K x y) * d y) := by
    intro x hx
    refine (schur_holder hpq hI (hkx x) hfm hwm hw0).trans ?_
    have hb : (∫⁻ y in I, ENNReal.ofReal (K x y) * w y) ^ (p - 1)
        ≤ ENNReal.ofReal α ^ (p - 1) * v x := by
      refine (ENNReal.rpow_le_rpow (h1 x hx) hp1.le).trans_eq ?_
      rw [ENNReal.ofReal_mul hα.le, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
        ← ENNReal.ofReal_rpow_of_pos (hg0 x hx), ← ENNReal.rpow_mul, hqp, ENNReal.rpow_one]
    refine (mul_le_mul' le_rfl hb).trans_eq ?_
    ring
  have hswap : ∫⁻ x in I, v x * ∫⁻ y in I, ENNReal.ofReal (K x y) * d y
      = ∫⁻ y in I, d y * ∫⁻ x in I, ENNReal.ofReal (K x y) * v x := by
    have hm : Measurable (Function.uncurry fun x y => v x * (ENNReal.ofReal (K x y) * d y)) :=
      (hvm.comp measurable_fst).mul ((measurable_ker hK).mul (hdm.comp measurable_snd))
    calc _ = ∫⁻ x in I, ∫⁻ y in I, v x * (ENNReal.ofReal (K x y) * d y) :=
          lintegral_congr fun x => (lintegral_const_mul _ ((hkx x).mul hdm)).symm
      _ = ∫⁻ y in I, ∫⁻ x in I, v x * (ENNReal.ofReal (K x y) * d y) :=
          lintegral_lintegral_swap hm.aemeasurable
      _ = _ := by
          refine lintegral_congr fun y => ?_
          rw [← lintegral_const_mul _ ((hky y).fun_mul hvm)]
          exact lintegral_congr fun x => by ring
  have hmain : ∫⁻ x in I, (∫⁻ y in I, ENNReal.ofReal (K x y) * f y) ^ p
      ≤ ENNReal.ofReal α ^ (p - 1) * ENNReal.ofReal β * ∫⁻ y in I, f y ^ p := by
    refine (setLIntegral_mono' hI hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1.le ENNReal.ofReal_ne_top),
      hswap, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hI fun y hy => ?_
    refine (mul_le_mul' le_rfl (h2 y hy)).trans_eq ?_
    have hc : w y ^ (1 - p) * w y ^ (p - 1) = 1 := by
      rw [← ENNReal.rpow_add _ _ (hw0 y hy).1 (hw0 y hy).2, sub_add_sub_cancel, sub_self,
        ENNReal.rpow_zero]
    rw [ENNReal.ofReal_mul hβ.le, ← ENNReal.ofReal_rpow_of_pos (hf0 y hy)]
    calc _ = ENNReal.ofReal β * f y ^ p * (w y ^ (1 - p) * w y ^ (p - 1)) := by
          simp only [hd, hw]; ring
      _ = _ := by rw [hc, mul_one]
  have hip : 0 ≤ 1 / p := by positivity
  refine (ENNReal.rpow_le_rpow hmain hip).trans_eq ?_
  have hexp : (p - 1) * (1 / p) = 1 / q := by
    have h := hpq.inv_add_inv_eq_one
    rw [one_div, one_div, sub_mul, mul_inv_cancel₀ hp0.ne', one_mul]
    linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ hip, ENNReal.mul_rpow_of_nonneg _ _ hip,
    ← ENNReal.rpow_mul, hexp, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_pos hα, ENNReal.ofReal_rpow_of_pos hβ]

/-- The bilinear form of the operator is bounded by `opNorm`. -/
theorem lintegral_le_opNorm (hpq : p.HolderConjugate q)
    (hK : Measurable (Function.uncurry K)) {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hfp : ∫⁻ y in I, f y ^ p ≠ ∞) (hgq : ∫⁻ x in I, g x ^ q ≠ ∞) :
    ∫⁻ x in I, g x * ∫⁻ y in I, ENNReal.ofReal (K x y) * f y ≤
      opNorm p I K * (∫⁻ y in I, f y ^ p) ^ (1 / p) * (∫⁻ x in I, g x ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  set T : ℝ → ℝ≥0∞ := fun x => ∫⁻ y in I, ENNReal.ofReal (K x y) * f y with hT
  have hTm : Measurable T := measurable_apply I hK hf
  set F := (∫⁻ y in I, f y ^ p) ^ (1 / p) with hF
  set G := (∫⁻ x in I, g x ^ q) ^ (1 / q) with hG
  have hFt : F ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfp
  have hGt : G ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hgq
  change ∫⁻ x in I, g x * T x ≤ opNorm p I K * F * G
  by_cases hF0 : F = 0
  · have h0 : ∫⁻ y in I, f y ^ p = 0 :=
      (ENNReal.rpow_eq_zero_iff_of_pos (by positivity)).1 hF0
    have hf0 : ∀ᵐ y ∂volume.restrict I, f y = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 h0] with y hy
      exact (ENNReal.rpow_eq_zero_iff_of_pos hp0).1 hy
    have hT0 : ∀ x, T x = 0 := fun x => by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hf0] with y hy
      rw [hy, mul_zero]
    simp [hT0]
  by_cases hG0 : G = 0
  · have h0 : ∫⁻ x in I, g x ^ q = 0 :=
      (ENNReal.rpow_eq_zero_iff_of_pos (by positivity)).1 hG0
    have : ∫⁻ x in I, g x * T x = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 h0] with x hx
      rw [(ENNReal.rpow_eq_zero_iff_of_pos hq0).1 hx, zero_mul]
    rw [this]
    exact zero_le
  have hFG0 : F * G ≠ 0 := mul_ne_zero hF0 hG0
  have hFGt : F * G ≠ ∞ := ENNReal.mul_ne_top hFt hGt
  rw [mul_assoc, ← ENNReal.div_le_iff hFG0 hFGt]
  refine le_sInf fun C hC => ?_
  rw [ENNReal.div_le_iff hFG0 hFGt, ← mul_assoc]
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) hpq
    (f := T) (g := g) hTm.aemeasurable hg.aemeasurable
  calc ∫⁻ x in I, g x * T x = ∫⁻ x in I, (T * g) x :=
        lintegral_congr fun x => mul_comm _ _
    _ ≤ (∫⁻ x in I, T x ^ p) ^ (1 / p) * G := key
    _ ≤ C * F * G := mul_le_mul' (hC f hf) le_rfl

end HomogeneousSections
