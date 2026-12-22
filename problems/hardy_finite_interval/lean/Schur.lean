module

public import problems.hardy_finite_interval.lean.Basic

/-!
# The Schur test for the weighted Hardy inequality on a finite interval

A positive solution `φ` of the dual equation gives the best constant `1 / μ`, and its multiples
are the only functions attaining equality.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HardyInterval

/-- `φ` is an extremal with primitive `F` and eigenvalue `μ` on `(a, b)`. -/
structure IsExtremal (p θ a b μ : ℝ) (F φ : ℝ → ℝ) : Prop where
  measurable : Measurable φ
  F_pos : ∀ x ∈ Ioo a b, 0 < F x
  F_bdd : ∃ M, ∀ x ∈ Ioo a b, F x ≤ M
  φ_pos : ∀ x ∈ Ioo a b, 0 < φ x
  primitive : ∀ x ∈ Ioo a b,
    ∫⁻ t in Ioo a x, ENNReal.ofReal (φ t) = ENNReal.ofReal (F x)
  dual : ∀ t ∈ Ioo a b,
    ∫⁻ x in Ioo t b, ENNReal.ofReal (F x ^ (p - 1) * x ^ (θ - p))
      = ENNReal.ofReal (t ^ θ * φ t ^ (p - 1) / μ)

variable {p θ a b μ : ℝ} {F φ : ℝ → ℝ} {f : ℝ → ℝ≥0∞}

private lemma measurable_prim (a : ℝ) (f : ℝ → ℝ≥0∞) :
    Measurable fun x => ∫⁻ t in Ioo a x, f t :=
  Monotone.measurable fun _ _ h => lintegral_mono_set (Ioo_subset_Ioo_right h)

private lemma swap_triangle {g k : ℝ → ℝ≥0∞} (hg : Measurable g) (hk : Measurable k) :
    ∫⁻ x in Ioo a b, (∫⁻ t in Ioo a x, g t) * k x
      = ∫⁻ t in Ioo a b, g t * ∫⁻ x in Ioo t b, k x := by
  set H : ℝ → ℝ → ℝ≥0∞ := fun x t =>
    {z : ℝ × ℝ | z.2 < z.1}.indicator (fun z => g z.2 * k z.1) (x, t) with hH
  have hHm : Measurable (Function.uncurry H) :=
    Measurable.indicator (by fun_prop) (measurableSet_lt measurable_snd measurable_fst)
  have h1 : ∀ x ∈ Ioo a b, (∫⁻ t in Ioo a x, g t) * k x = ∫⁻ t in Ioo a b, H x t := by
    intro x hx
    have : (fun t => H x t) = (Iio x).indicator (fun t => g t * k x) := by
      funext t
      simp only [hH, indicator_apply, mem_ofPred_eq, mem_Iio]
    have hs : Iio x ∩ Ioo a b = Ioo a x := by
      ext t
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
    rw [this, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hs, lintegral_mul_const _ hg]
  have h2 : ∀ t ∈ Ioo a b, ∫⁻ x in Ioo a b, H x t = g t * ∫⁻ x in Ioo t b, k x := by
    intro t ht
    have : (fun x => H x t) = (Ioi t).indicator (fun x => g t * k x) := by
      funext x
      simp only [hH, indicator_apply, mem_ofPred_eq, mem_Ioi]
    have hs : Ioi t ∩ Ioo a b = Ioo t b := by
      ext x
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.1.trans h.1, h.2⟩⟩
    rw [this, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hs, lintegral_const_mul _ hk]
  rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_lintegral_swap hHm.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioo h2]

private noncomputable def kern (p θ a : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t)) ^ (p - 1) * ENNReal.ofReal (x ^ (θ - p))

private noncomputable def dens (p : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  f t ^ p * ENNReal.ofReal (φ t) ^ (1 - p)

private lemma measurable_kern (p θ a : ℝ) (φ : ℝ → ℝ) : Measurable (kern p θ a φ) := by
  have := measurable_prim a fun t => ENNReal.ofReal (φ t)
  unfold kern
  fun_prop

private lemma measurable_dens (p : ℝ) (hφ : Measurable φ) (hf : Measurable f) :
    Measurable (dens p φ f) := by
  unfold dens
  fun_prop

private lemma kern_eq (h : IsExtremal p θ a b μ F φ) {x : ℝ} (hx : x ∈ Ioo a b) :
    kern p θ a φ x = ENNReal.ofReal (F x ^ (p - 1) * x ^ (θ - p)) := by
  have hF := h.F_pos x hx
  rw [kern, h.primitive x hx, ENNReal.ofReal_rpow_of_pos hF,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma kern_pos (ha : 0 < a) (h : IsExtremal p θ a b μ F φ) {x : ℝ} (hx : x ∈ Ioo a b) :
    kern p θ a φ x ≠ 0 ∧ kern p θ a φ x ≠ ∞ := by
  have hF := h.F_pos x hx
  have hx0 : 0 < x := ha.trans hx.1
  rw [kern_eq h hx]
  exact ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top⟩

private lemma integral_kern (h : IsExtremal p θ a b μ F φ) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∫⁻ x in Ioo t b, kern p θ a φ x = ENNReal.ofReal (t ^ θ * φ t ^ (p - 1) / μ) := by
  rw [← h.dual t ht]
  exact setLIntegral_congr_fun measurableSet_Ioo fun x hx =>
    kern_eq h ⟨ht.1.trans hx.1, hx.2⟩

private lemma left_integrand (hp : 1 < p) (ha : 0 < a) (f : ℝ → ℝ≥0∞) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    ((∫⁻ t in Ioo a x, f t) / ENNReal.ofReal x) ^ p * ENNReal.ofReal (x ^ θ)
      = (∫⁻ t in Ioo a x, f t) ^ p * ENNReal.ofReal (x ^ (θ - p)) := by
  have hx0 : 0 < x := ha.trans hx.1
  rw [ENNReal.div_rpow_of_nonneg _ _ (by linarith), ENNReal.ofReal_rpow_of_pos hx0,
    div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hx0, div_eq_inv_mul]

private lemma holder (hp : 1 < p) (h : IsExtremal p θ a b μ F φ) (hf : Measurable f) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    (∫⁻ t in Ioo a x, f t) ^ p
      ≤ (∫⁻ t in Ioo a x, dens p φ f t)
        * (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t)) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set q := p / (p - 1) with hq
  have hq0 : 0 < q := hpq.symm.pos
  have hpq1 : 1 / q * p = p - 1 := by
    rw [hq]; field_simp [(by linarith : p - 1 ≠ 0)]
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (φ t) with hw
  have hwm : Measurable w := h.measurable.ennreal_ofReal
  have hw0 : ∀ t ∈ Ioo a x, w t ≠ 0 ∧ w t ≠ ∞ := fun t ht =>
    ⟨(ENNReal.ofReal_pos.2 (h.φ_pos t ⟨ht.1, ht.2.trans hx.2⟩)).ne', ENNReal.ofReal_ne_top⟩
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo a x)) hpq
    (f := fun t => f t * w t ^ (-(1 / q))) (g := fun t => w t ^ (1 / q))
    (by fun_prop) (by fun_prop)
  have e1 : ∫⁻ t in Ioo a x, ((fun t => f t * w t ^ (-(1 / q))) * fun t => w t ^ (1 / q)) t
      = ∫⁻ t in Ioo a x, f t := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ (hw0 t ht).1 (hw0 t ht).2, neg_add_cancel,
      ENNReal.rpow_zero, mul_one]
  have e2 : ∫⁻ t in Ioo a x, (f t * w t ^ (-(1 / q))) ^ p
      = ∫⁻ t in Ioo a x, dens p φ f t := by
    refine lintegral_congr fun t => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, neg_mul, hpq1, neg_sub]
    rfl
  have e3 : ∫⁻ t in Ioo a x, (w t ^ (1 / q)) ^ q = ∫⁻ t in Ioo a x, w t := by
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [e1, e2, e3] at key
  refine (ENNReal.rpow_le_rpow key hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hpq1]

private lemma integral_dens_kern (hμ : 0 < μ) (h : IsExtremal p θ a b μ F φ)
    (hf : Measurable f) :
    ∫⁻ x in Ioo a b, (∫⁻ t in Ioo a x, dens p φ f t) * kern p θ a φ x
      = ENNReal.ofReal (1 / μ) * hardyRight p θ a b f := by
  rw [swap_triangle (measurable_dens p h.measurable hf) (measurable_kern p θ a φ), hardyRight,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hφ := h.φ_pos t ht
  have e : ENNReal.ofReal (t ^ θ * φ t ^ (p - 1) / μ)
      = ENNReal.ofReal (1 / μ) * ENNReal.ofReal (t ^ θ) * ENNReal.ofReal (φ t) ^ (p - 1) := by
    rw [ENNReal.ofReal_rpow_of_pos hφ, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul' (by positivity)]
    congr 1
    ring
  have c : ENNReal.ofReal (φ t) ^ (1 - p) * ENNReal.ofReal (φ t) ^ (p - 1) = 1 := by
    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hφ).ne' ENNReal.ofReal_ne_top,
      sub_add_sub_cancel, sub_self, ENNReal.rpow_zero]
  simp only [integral_kern h ht, e, dens]
  calc _ = ENNReal.ofReal (1 / μ) * (f t ^ p * ENNReal.ofReal (t ^ θ))
        * (ENNReal.ofReal (φ t) ^ (1 - p) * ENNReal.ofReal (φ t) ^ (p - 1)) := by ring
    _ = _ := by rw [c, mul_one]

private lemma left_le_kern (hp : 1 < p) (h : IsExtremal p θ a b μ F φ)
    (hf : Measurable f) {x : ℝ} (hx : x ∈ Ioo a b) :
    (∫⁻ t in Ioo a x, f t) ^ p * ENNReal.ofReal (x ^ (θ - p))
      ≤ (∫⁻ t in Ioo a x, dens p φ f t) * kern p θ a φ x := by
  rw [kern, ← mul_assoc]
  exact mul_le_mul_left (holder hp h hf hx) _

/-- The weighted Hardy inequality with constant `1 / μ`. -/
theorem hardyLeft_le (hp : 1 < p) (ha : 0 < a) (_hab : a < b) (hμ : 0 < μ)
    (h : IsExtremal p θ a b μ F φ) (hf : Measurable f) :
    hardyLeft p θ a b f ≤ ENNReal.ofReal (1 / μ) * hardyRight p θ a b f := by
  rw [← integral_dens_kern hμ h hf, hardyLeft]
  refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
  rw [left_integrand hp ha f hx]
  exact left_le_kern hp h hf hx

/-- The extremal `φ` attains equality. -/
theorem hardyLeft_eq (hp : 1 < p) (ha : 0 < a) (_hab : a < b) (hμ : 0 < μ)
    (h : IsExtremal p θ a b μ F φ) :
    hardyLeft p θ a b (fun x => ENNReal.ofReal (φ x))
      = ENNReal.ofReal (1 / μ) * hardyRight p θ a b (fun x => ENNReal.ofReal (φ x)) := by
  have hφm : Measurable fun x => ENNReal.ofReal (φ x) := h.measurable.ennreal_ofReal
  rw [← integral_dens_kern hμ h hφm, hardyLeft]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have e : ∫⁻ t in Ioo a x, dens p φ (fun x => ENNReal.ofReal (φ x)) t
      = ∫⁻ t in Ioo a x, ENNReal.ofReal (φ t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hφ := h.φ_pos t ⟨ht.1, ht.2.trans hx.2⟩
    simp only [dens]
    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hφ).ne' ENNReal.ofReal_ne_top,
      add_sub_cancel, ENNReal.rpow_one]
  have hG0 : (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t)) ≠ 0 := by
    rw [h.primitive x hx]; exact (ENNReal.ofReal_pos.2 (h.F_pos x hx)).ne'
  have hGt : (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t)) ≠ ∞ := by
    rw [h.primitive x hx]; exact ENNReal.ofReal_ne_top
  have hpow : (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t)) ^ p
      = (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t))
        * (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t)) ^ (p - 1) := by
    conv_rhs => enter [1]; rw [← ENNReal.rpow_one (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t))]
    rw [← ENNReal.rpow_add _ _ hG0 hGt, add_sub_cancel]
  simp only [left_integrand hp ha _ hx, e, kern]
  rw [hpow, mul_assoc]

/-- The right side evaluated at the extremal is positive and finite. -/
theorem hardyRight_pos_lt_top (hp : 1 < p) (ha : 0 < a) (hab : a < b) (hμ : 0 < μ)
    (h : IsExtremal p θ a b μ F φ) :
    0 < hardyRight p θ a b (fun x => ENNReal.ofReal (φ x))
      ∧ hardyRight p θ a b (fun x => ENNReal.ofReal (φ x)) < ∞ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hφm : Measurable fun x => ENNReal.ofReal (φ x) := h.measurable.ennreal_ofReal
  constructor
  · rw [hardyRight, setLIntegral_pos_iff (by fun_prop)]
    have : Ioo a b ⊆ Function.support
        (fun x => ENNReal.ofReal (φ x) ^ p * ENNReal.ofReal (x ^ θ)) ∩ Ioo a b := by
      intro x hx
      refine ⟨?_, hx⟩
      have hφ := h.φ_pos x hx
      have hx0 : 0 < x := ha.trans hx.1
      rw [Function.mem_support, ENNReal.ofReal_rpow_of_pos hφ,
        ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono this)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have hcont : ∀ r : ℝ, ContinuousOn (fun x : ℝ => x ^ r) (Icc a b) := fun r =>
    continuousOn_id.rpow_const fun x hx => Or.inl (ha.trans_le hx.1).ne'
  obtain ⟨M, hM⟩ := h.F_bdd
  set C := ∫⁻ x in Ioo a b, ENNReal.ofReal (M ^ (p - 1) * x ^ (θ - p)) with hC
  have hCt : C < ∞ :=
    ((((hcont (θ - p)).const_smul (M ^ (p - 1))).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).setLIntegral_lt_top
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) (hcont θ)
  have hm : 0 < y ^ θ := Real.rpow_pos_of_pos (ha.trans_le hy.1) θ
  obtain ⟨z, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) (hcont θ)
  set B := (μ * C.toReal / y ^ θ) ^ (p - 1)⁻¹ with hB
  have hbound : ∀ t ∈ Ioo a b, φ t ≤ B := by
    intro t ht
    have hφ := h.φ_pos t ht
    have h1 : ENNReal.ofReal (t ^ θ * φ t ^ (p - 1) / μ) ≤ C := by
      rw [← integral_kern h ht]
      refine (lintegral_mono_set (Ioo_subset_Ioo_left ht.1.le)).trans
        (setLIntegral_mono' measurableSet_Ioo fun x hx => ?_)
      rw [kern_eq h hx]
      have hx0 : 0 < x := ha.trans hx.1
      have := (h.F_pos x hx).le
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow this (hM x hx) hp1.le) (by positivity))
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hCt.ne).1 h1
    rw [div_le_iff₀ hμ] at h2
    have h3 : y ^ θ * φ t ^ (p - 1) ≤ μ * C.toReal := by
      refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (h2.trans_eq (mul_comm _ _))
      exact hmin (Ioo_subset_Icc_self ht)
    rw [hB, Real.le_rpow_inv_iff_of_pos hφ.le (by positivity) hp1, le_div_iff₀ hm, mul_comm]
    exact h3
  calc hardyRight p θ a b (fun x => ENNReal.ofReal (φ x))
      ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal B ^ p * ENNReal.ofReal (z ^ θ) := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
        exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hbound x hx)) hp0.le)
          (ENNReal.ofReal_le_ofReal (hmax (Ioo_subset_Icc_self hx)))
    _ < ∞ := by
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top

/-- The best constant is `1 / μ`. -/
theorem hardyConst_eq (hp : 1 < p) (ha : 0 < a) (hab : a < b) (hμ : 0 < μ)
    (h : IsExtremal p θ a b μ F φ) : hardyConst p θ a b = ENNReal.ofReal (1 / μ) := by
  refine le_antisymm (sInf_le fun f hf => hardyLeft_le hp ha hab hμ h hf) (le_sInf fun C hC => ?_)
  have h1 := hC _ h.measurable.ennreal_ofReal
  rw [hardyLeft_eq hp ha hab hμ h] at h1
  have h2 := hardyRight_pos_lt_top hp ha hab hμ h
  exact (ENNReal.mul_le_mul_iff_left h2.1.ne' h2.2.ne).1 h1

private lemma holder_eq (hp : 1 < p) (h : IsExtremal p θ a b μ F φ) (hf : Measurable f) {x : ℝ}
    (hx : x ∈ Ioo a b) (hB : ∫⁻ t in Ioo a x, dens p φ f t ≠ ∞)
    (heq : (∫⁻ t in Ioo a x, f t) ^ p
      = (∫⁻ t in Ioo a x, dens p φ f t)
        * (∫⁻ t in Ioo a x, ENNReal.ofReal (φ t)) ^ (p - 1)) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      ∀ᵐ t ∂volume.restrict (Ioo a x), f t = c * ENNReal.ofReal (φ t) := by
  have hp0 : 0 < p := by linarith
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (φ t) with hw
  have hwm : Measurable w := h.measurable.ennreal_ofReal
  set m := volume.restrict (Ioo a x) with hm
  set G := ∫⁻ t, w t ∂m with hG
  set A := ∫⁻ t, f t ∂m with hA
  set D := ∫⁻ t, dens p φ f t ∂m with hD
  have hGF : G = ENNReal.ofReal (F x) := h.primitive x hx
  have hG0 : G ≠ 0 := by rw [hGF]; exact (ENNReal.ofReal_pos.2 (h.F_pos x hx)).ne'
  have hGt : G ≠ ∞ := by rw [hGF]; exact ENNReal.ofReal_ne_top
  have hAt : A ≠ ∞ := by
    intro hc
    rw [hc, ENNReal.top_rpow_of_pos hp0] at heq
    exact ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by linarith) hGt) heq.symm
  have hw0 : ∀ᵐ t ∂m, w t ≠ 0 ∧ w t ≠ ∞ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨(ENNReal.ofReal_pos.2 (h.φ_pos t ⟨ht.1, ht.2.trans hx.2⟩)).ne', ENNReal.ofReal_ne_top⟩
  have hfin : ∀ᵐ t ∂m, f t ≠ ∞ := by
    filter_upwards [ae_lt_top (measurable_dens p h.measurable hf) hB, hw0] with t ht hwt hc
    have : w t ^ (1 - p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hwt.1, hwt.2]
    change f t ^ p * w t ^ (1 - p) < ∞ at ht
    rw [hc, ENNReal.top_rpow_of_pos hp0, ENNReal.top_mul this] at ht
    exact lt_irrefl _ ht
  set ν := m.withDensity w with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hGt
  have hνu : ν univ = G := by rw [hν, withDensity_apply _ .univ, Measure.restrict_univ]
  have : NeZero ν := ⟨fun hc => hG0 (by rw [← hνu, hc]; rfl)⟩
  set r : ℝ → ℝ≥0∞ := fun t => f t / w t with hr
  have hrm : Measurable r := hf.div hwm
  have hr1 : ∫⁻ t, r t ∂ν = A := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hwm hrm]
    refine lintegral_congr_ae ?_
    filter_upwards [hw0] with t ht
    exact ENNReal.mul_div_cancel ht.1 ht.2
  have hrp : ∫⁻ t, r t ^ p ∂ν = D := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hwm (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [hw0] with t ht
    change w t * (f t / w t) ^ p = f t ^ p * w t ^ (1 - p)
    rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, ENNReal.rpow_sub _ _ ht.1 ht.2,
      ENNReal.rpow_one, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hrt : ∀ᵐ t ∂ν, r t < ∞ := by
    refine (withDensity_absolutelyContinuous m w).ae_le ?_
    filter_upwards [hfin, hw0] with t ht hwt
    exact ENNReal.div_lt_top ht hwt.1
  set s : ℝ → ℝ := fun t => (r t).toReal with hs
  have hrpt : ∀ᵐ t ∂ν, r t ^ p < ∞ := by
    filter_upwards [hrt] with t ht
    exact ENNReal.rpow_lt_top_of_nonneg hp0.le ht.ne
  have hsi : Integrable s ν :=
    integrable_toReal_of_lintegral_ne_top hrm.aemeasurable (by rw [hr1]; exact hAt)
  have hsp : (fun t => s t ^ p) = fun t => (r t ^ p).toReal :=
    funext fun t => ENNReal.toReal_rpow _ _
  have hspi : Integrable ((fun y : ℝ => y ^ p) ∘ s) ν := by
    change Integrable (fun t => s t ^ p) ν
    rw [hsp]
    exact integrable_toReal_of_lintegral_ne_top (by fun_prop) (by rw [hrp]; exact hB)
  have i1 : ∫ t, s t ∂ν = A.toReal := by rw [← hr1]; exact integral_toReal hrm.aemeasurable hrt
  have i2 : ∫ t, s t ^ p ∂ν = D.toReal := by
    rw [hsp, ← hrp]; exact integral_toReal (by fun_prop) hrpt
  have hmass : ν.real univ = G.toReal := by rw [measureReal_def, hνu]
  rcases (strictConvexOn_rpow hp).ae_eq_const_or_map_average_lt (μ := ν) (f := s)
      (continuousOn_id.rpow_const fun _ _ => Or.inr hp0.le) isClosed_Ici
      (ae_of_all _ fun t => ENNReal.toReal_nonneg) hsi hspi with hc | hlt
  · refine ⟨ENNReal.ofReal (⨍ t, s t ∂ν), ENNReal.ofReal_ne_top, ?_⟩
    have hc' := (ae_withDensity_iff hwm).1 hc
    filter_upwards [hc', hw0, hfin] with t ht hwt hft
    have h1 : r t = ENNReal.ofReal (⨍ t, s t ∂ν) := by
      rw [← show s t = ⨍ t, s t ∂ν from ht hwt.1]
      exact (ENNReal.ofReal_toReal (ENNReal.div_lt_top hft hwt.1).ne).symm
    rw [← h1]
    exact (ENNReal.div_mul_cancel hwt.1 hwt.2).symm
  · exfalso
    have hGr : 0 < G.toReal := ENNReal.toReal_pos hG0 hGt
    rw [average_eq, average_eq, i1, i2, hmass, smul_eq_mul, smul_eq_mul] at hlt
    have heqr : A.toReal ^ p = D.toReal * G.toReal ^ (p - 1) := by
      rw [ENNReal.toReal_rpow, heq, ENNReal.toReal_mul, ENNReal.toReal_rpow]
    have e : (G.toReal⁻¹ * A.toReal) ^ p = G.toReal⁻¹ * D.toReal := by
      rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, heqr, Real.inv_rpow hGr.le,
        Real.rpow_sub_one hGr.ne']
      have : G.toReal ^ p ≠ 0 := (Real.rpow_pos_of_pos hGr p).ne'
      field_simp
    exact lt_irrefl _ (e ▸ hlt)

/-- Equality holds exactly for the multiples of the extremal. -/
theorem eq_iff (hp : 1 < p) (ha : 0 < a) (hab : a < b) (hμ : 0 < μ)
    (h : IsExtremal p θ a b μ F φ) (hf : Measurable f) (hfin : hardyRight p θ a b f < ∞) :
    hardyLeft p θ a b f = ENNReal.ofReal (1 / μ) * hardyRight p θ a b f ↔
      ∃ c : ℝ≥0∞, c ≠ ∞ ∧
        f =ᵐ[volume.restrict (Ioo a b)] fun x => c * ENNReal.ofReal (φ x) := by
  have hp0 : 0 < p := by linarith
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (φ t) with hw
  have hwm : Measurable w := h.measurable.ennreal_ofReal
  constructor
  swap
  · rintro ⟨c, hc, hfc⟩
    have hcp : c ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hc
    have hL : hardyLeft p θ a b f = c ^ p * hardyLeft p θ a b w := by
      rw [hardyLeft, hardyLeft, ← lintegral_const_mul' _ _ hcp]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have : ∫⁻ t in Ioo a x, f t = c * ∫⁻ t in Ioo a x, w t := by
        rw [← lintegral_const_mul' _ _ hc]
        exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right hx.2.le) hfc)
      simp only [this]
      rw [mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
    have hR : hardyRight p θ a b f = c ^ p * hardyRight p θ a b w := by
      rw [hardyRight, hardyRight, ← lintegral_const_mul' _ _ hcp]
      refine lintegral_congr_ae ?_
      filter_upwards [hfc] with x hx
      rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
    rw [hL, hR, hardyLeft_eq hp ha hab hμ h, mul_left_comm]
  intro heq
  set g := dens p φ f with hg
  have hgm : Measurable g := measurable_dens p h.measurable hf
  set U : ℝ → ℝ≥0∞ := fun x => (∫⁻ t in Ioo a x, f t) ^ p * ENNReal.ofReal (x ^ (θ - p))
  set V : ℝ → ℝ≥0∞ := fun x => (∫⁻ t in Ioo a x, g t) * kern p θ a φ x
  have hUm : Measurable U := by
    have := measurable_prim a f
    fun_prop
  have hVm : Measurable V := (measurable_prim a g).mul (measurable_kern p θ a φ)
  have hV : ∫⁻ x in Ioo a b, V x = ENNReal.ofReal (1 / μ) * hardyRight p θ a b f :=
    integral_dens_kern hμ h hf
  have hVt : ∫⁻ x in Ioo a b, V x ≠ ∞ := by
    rw [hV]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hU : ∫⁻ x in Ioo a b, U x = ∫⁻ x in Ioo a b, V x := by
    rw [hV, ← heq, hardyLeft]
    exact setLIntegral_congr_fun measurableSet_Ioo fun x hx => (left_integrand hp ha f hx).symm
  have hUV : U =ᵐ[volume.restrict (Ioo a b)] V := by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ (hU ▸ hVt) hVm.aemeasurable hU.ge
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact left_le_kern hp h hf hx
  have hVfin := ae_lt_top hVm hVt
  set Good : ℝ → Prop := fun x => ∃ c : ℝ≥0∞, c ≠ ∞ ∧
    ∀ᵐ t ∂volume.restrict (Ioo a x), f t = c * w t
  have hgood : ∀ᵐ x ∂volume.restrict (Ioo a b), Good x := by
    filter_upwards [hUV, hVfin, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    have hk := kern_pos ha h hx
    have hD : ∫⁻ t in Ioo a x, g t ≠ ∞ := by
      intro hc
      simp only [V, hc, ENNReal.top_mul hk.1] at h2
      exact lt_irrefl _ h2
    refine holder_eq hp h hf hx hD ?_
    have hx0 : 0 < x := ha.trans hx.1
    have hxp : ENNReal.ofReal (x ^ (θ - p)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine (ENNReal.mul_left_inj hxp ENNReal.ofReal_ne_top).1 ?_
    rw [mul_assoc]
    exact h1
  have hex : ∀ y < b, ∃ x, y < x ∧ x ∈ Ioo a b ∧ Good x := by
    intro y hy
    by_contra hc
    have h0 : volume (Ioo (max a y) b) = 0 := by
      have hsub : Ioo (max a y) b ⊆ Ioo a b := Ioo_subset_Ioo_left (le_max_left _ _)
      have := ae_restrict_of_ae_restrict_of_subset hsub hgood
      rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← eventually_false_iff_eq_bot]
      filter_upwards [this, ae_restrict_mem measurableSet_Ioo] with x hx hxm
      exact hc ⟨x, (le_max_right _ _).trans_lt hxm.1, hsub hxm, hx⟩
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    have := max_lt hab hy
    linarith
  obtain ⟨u, _, hub, hu⟩ := exists_seq_strictMono_tendsto' hab
  choose X hX hXm hXg using fun n => hex (u n) (hub n).2
  choose c hct hc using hXg
  have hcc : ∀ n, c n = c 0 := by
    intro n
    set y := min (X n) (X 0) with hy
    have hym : y ∈ Ioo a b := ⟨lt_min (hXm n).1 (hXm 0).1, (min_le_left _ _).trans_lt (hXm n).2⟩
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (min_le_left (X n) (X 0))) (hc n)
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (min_le_right (X n) (X 0))) (hc 0)
    have : NeZero (volume.restrict (Ioo a y)) := ⟨by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
      linarith [hym.1]⟩
    obtain ⟨t, ⟨e1, e2⟩, ht⟩ :=
      ((h1.and h2).and (ae_restrict_mem measurableSet_Ioo)).exists
    have hφ := h.φ_pos t ⟨ht.1, ht.2.trans hym.2⟩
    exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 hφ).ne' ENNReal.ofReal_ne_top).1
      (e1.symm.trans e2)
  refine ⟨c 0, hct 0, ?_⟩
  have hU' : Ioo a b = ⋃ n, Ioo a (X n) := by
    ext t
    rw [mem_iUnion]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := (hu.eventually_const_lt ht.2).exists
      exact ⟨n, ht.1, hn.trans (hX n)⟩
    · rintro ⟨n, hn⟩
      exact ⟨hn.1, hn.2.trans (hXm n).2⟩
  rw [hU']
  refine (ae_restrict_iUnion_iff _ _).2 fun n => ?_
  rw [← hcc n]
  exact hc n

end HardyInterval
