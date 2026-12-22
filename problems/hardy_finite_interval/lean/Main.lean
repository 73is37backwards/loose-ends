module

public import problems.hardy_finite_interval.lean.Schur
public import problems.hardy_finite_interval.lean.Extremal
public import problems.hardy_finite_interval.lean.Time
public import problems.hardy_finite_interval.lean.Asymptotic

/-!
# The sharp constant in Hardy's inequality on a finite interval

`hardyConst_eq_inv` is the exact formula for the best constant, `exists_extremal_iff` describes the
extremal functions, and `tendsto_deficit` is the limit asked for by Gadjev.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HardyInterval

variable {p θ a b μ : ℝ}

lemma muCrit_nonneg (hp : 1 < p) (κ : ℝ) : 0 ≤ muCrit p κ :=
  Real.rpow_nonneg (div_nonneg (le_max_right _ _) (by linarith)) _

/-- The construction in `Extremal` gives the data used in `Schur`. -/
lemma exists_isExtremal (hp : 1 < p) (ha : 0 < a) (hab : a < b)
    (hμ : muCrit p (p - 1 - θ) < μ) (hT : T p (p - 1 - θ) μ = Real.log (b / a)) :
    ∃ F φ : ℝ → ℝ, IsExtremal p θ a b μ F φ := by
  obtain ⟨F, φ, h1, h2, h3, h4, h5, h6⟩ :=
    exists_extremal hp ha hab ((P_pos_iff hp _ _).2 hμ) hT
  exact ⟨F, φ, h1, h2, h3, h4, h5, h6⟩

/-- **Exact formula.** If `μ` is the solution above the critical value of
`∫₀^∞ ds / (μ - κ s + (p - 1) s ^ q) = log (b / a)`, `κ = p - 1 - θ`, then `1 / μ` is the best
constant in the weighted Hardy inequality on `(a, b)`. -/
theorem hardyConst_eq_inv (hp : 1 < p) (ha : 0 < a) (hab : a < b)
    (hμ : muCrit p (p - 1 - θ) < μ) (hT : T p (p - 1 - θ) μ = Real.log (b / a)) :
    hardyConst p θ a b = ENNReal.ofReal (1 / μ) := by
  obtain ⟨F, φ, h⟩ := exists_isExtremal hp ha hab hμ hT
  exact hardyConst_eq hp ha hab ((muCrit_nonneg hp _).trans_lt hμ) h

/-- There is exactly one such `μ`. -/
theorem existsUnique_hardyConst (hp : 1 < p) (θ : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃! μ, muCrit p (p - 1 - θ) < μ ∧ T p (p - 1 - θ) μ = Real.log (b / a) :=
  existsUnique_mu hp _ (Real.log_pos ((one_lt_div ha).2 hab))

/-- **Extremal functions.** The best constant is attained exactly by the multiples of one positive
function. -/
theorem exists_extremal_iff (hp : 1 < p) (θ : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x ∈ Ioo a b, 0 < φ x) ∧
      hardyRight p θ a b (fun x => ENNReal.ofReal (φ x)) < ∞ ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f → hardyRight p θ a b f < ∞ →
        (hardyLeft p θ a b f = hardyConst p θ a b * hardyRight p θ a b f ↔
          ∃ c : ℝ≥0∞, c ≠ ∞ ∧
            f =ᵐ[volume.restrict (Ioo a b)] fun x => c * ENNReal.ofReal (φ x)) := by
  obtain ⟨μ, ⟨hμ, hT⟩, -⟩ := existsUnique_hardyConst hp θ ha hab
  obtain ⟨F, φ, h⟩ := exists_isExtremal hp ha hab hμ hT
  have hμ0 := (muCrit_nonneg hp _).trans_lt hμ
  refine ⟨φ, h.measurable, h.φ_pos, (hardyRight_pos_lt_top hp ha hab hμ0 h).2, fun f hf hfin => ?_⟩
  rw [hardyConst_eq_inv hp ha hab hμ hT]
  exact eq_iff hp ha hab hμ0 h hf hfin

/-- The solution `μ(L)` of `T μ = L` satisfies `L² (μ(L) - μ_*) → 2 π² / A`. -/
lemma tendsto_sq_mul_gap {κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) {m : ℝ → ℝ}
    (hm : ∀ L, 0 < L → muCrit p κ < m L ∧ T p κ (m L) = L) :
    Tendsto (fun L => L ^ 2 * (m L - muCrit p κ)) atTop
        (𝓝 (Real.pi ^ 2 * (2 / (p / (p - 1) * (κ / p) ^ (2 - p))))) ∧
      Tendsto m atTop (𝓝 (muCrit p κ)) := by
  have hc : muCrit p κ = (κ / p) ^ p := by rw [muCrit, max_eq_left hκ.le]
  -- the gap tends to zero, by monotonicity of `T`
  have h0 : Tendsto (fun L => m L - muCrit p κ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine Metric.tendsto_atTop.2 fun ε hε => ?_
      have hε' : muCrit p κ + ε ∈ Ioi (muCrit p κ) := by simpa using hε
      refine ⟨max 1 (T p κ (muCrit p κ + ε) + 1), fun L hL => ?_⟩
      have hL0 : 0 < L := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hL)
      have hL1 : T p κ (muCrit p κ + ε) < T p κ (m L) := by
        rw [(hm L hL0).2]
        linarith [(le_max_right (1 : ℝ) _).trans hL]
      have := ((T_strictAntiOn hp κ).lt_iff_gt hε' (hm L hL0).1).1 hL1
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 (hm L hL0).1)]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with L hL
      exact sub_pos.2 (hm L hL).1
  constructor
  · have h1 := ((tendsto_sqrt_mul_T hp hκ).comp h0).pow 2
    have hA : (0 : ℝ) ≤ 2 / (p / (p - 1) * (κ / p) ^ (2 - p)) := by
      have : 0 < p - 1 := by linarith
      positivity
    rw [mul_pow, Real.sq_sqrt hA] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have h2 := hm L hL
    simp only [Function.comp_apply]
    rw [← hc, add_sub_cancel, h2.2, mul_pow, Real.sq_sqrt (sub_pos.2 h2.1).le, mul_comm]
  · have := (tendsto_nhdsWithin_iff.1 h0).1.add_const (muCrit p κ)
    simpa using this

/-- **Long intervals.** For `κ = p - 1 - θ > 0`, the best constant on `(a, b)` differs from the
constant `(p / κ) ^ p` of the half-line by `(2 π² (p - 1) / p) (p / κ) ^ (p + 2) / log² (b / a)`, up
to a factor tending to one as `b / a → ∞`. -/
theorem tendsto_deficit_weighted (hp : 1 < p) (hθ : θ < p - 1) :
    Tendsto (fun r : ℝ × ℝ => Real.log (r.2 / r.1) ^ 2 *
        ((p / (p - 1 - θ)) ^ p - (hardyConst p θ r.1 r.2).toReal))
      (comap (fun r => r.2 / r.1) atTop ⊓ 𝓟 {r | 0 < r.1})
      (𝓝 (2 * Real.pi ^ 2 * (p - 1) / p * (p / (p - 1 - θ)) ^ (p + 2))) := by
  set κ := p - 1 - θ with hκdef
  have hκ : 0 < κ := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hc : muCrit p κ = (κ / p) ^ p := by rw [muCrit, max_eq_left hκ.le]
  have hc0 : 0 < muCrit p κ := by rw [hc]; positivity
  choose! m hm using fun L (hL : 0 < L) => (existsUnique_mu hp κ hL).exists
  obtain ⟨h1, h2⟩ := tendsto_sq_mul_gap hp hκ hm
  -- the limit for the function `1 / μ(L)`
  have h3 : Tendsto (fun L => L ^ 2 * ((p / κ) ^ p - 1 / m L)) atTop
      (𝓝 (2 * Real.pi ^ 2 * (p - 1) / p * (p / κ) ^ (p + 2))) := by
    have h4 := h1.mul ((h2.const_mul (muCrit p κ)).inv₀ (mul_pos hc0 hc0).ne')
    have hval : Real.pi ^ 2 * (2 / (p / (p - 1) * (κ / p) ^ (2 - p))) *
        (muCrit p κ * muCrit p κ)⁻¹ = 2 * Real.pi ^ 2 * (p - 1) / p * (p / κ) ^ (p + 2) := by
      have hr : 0 < κ / p := by positivity
      have e1 : (p / κ) ^ (p + 2) = ((κ / p) ^ (p + 2))⁻¹ := by
        rw [← Real.inv_rpow hr.le, inv_div]
      have e2 : (κ / p) ^ (2 - p) * ((κ / p) ^ p * (κ / p) ^ p) = (κ / p) ^ (p + 2) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 1
        ring
      rw [e1, ← e2, hc]
      have : 0 < (κ / p) ^ p := by positivity
      have : 0 < (κ / p) ^ (2 - p) := by positivity
      field_simp
    rw [hval] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hmL : 0 < m L := hc0.trans (hm L hL).1
    have e3 : (p / κ) ^ p = (muCrit p κ)⁻¹ := by
      rw [hc, ← Real.inv_rpow (by positivity), inv_div]
    rw [e3]
    field_simp
  have hlog : Tendsto (fun r : ℝ × ℝ => Real.log (r.2 / r.1))
      (comap (fun r => r.2 / r.1) atTop ⊓ 𝓟 {r | 0 < r.1}) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_comap).mono_left inf_le_left
  refine (h3.comp hlog).congr' ?_
  have hr1 : ∀ᶠ r : ℝ × ℝ in comap (fun r => r.2 / r.1) atTop ⊓ 𝓟 {r | 0 < r.1},
      1 < r.2 / r.1 :=
    (tendsto_comap.mono_left inf_le_left).eventually (eventually_gt_atTop 1)
  have hr2 : ∀ᶠ r : ℝ × ℝ in comap (fun r => r.2 / r.1) atTop ⊓ 𝓟 {r | 0 < r.1}, 0 < r.1 :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [hr1, hr2] with r hr hr0
  have hL := hm _ (Real.log_pos hr)
  have hpos : 0 < m (Real.log (r.2 / r.1)) := hc0.trans hL.1
  simp only [Function.comp_apply]
  rw [hardyConst_eq_inv hp hr0 ((one_lt_div hr0).1 hr) hL.1 hL.2,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Gadjev's question.** With `q = p / (p - 1)`, `log² (b / a) (q ^ p - d(a, b)) → 2 π² q ^ (p + 1)`
as `b / a → ∞`, uniformly in `a`. -/
theorem tendsto_deficit (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ a b : ℝ, 0 < a → R ≤ b / a →
      |Real.log (b / a) ^ 2 * ((p / (p - 1)) ^ p - (hardyConst p 0 a b).toReal) -
        2 * Real.pi ^ 2 * (p / (p - 1)) ^ (p + 1)| < ε := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have h := tendsto_deficit_weighted (θ := 0) hp hp1
  have hval : 2 * Real.pi ^ 2 * (p - 1) / p * (p / (p - 1 - 0)) ^ (p + 2) =
      2 * Real.pi ^ 2 * (p / (p - 1)) ^ (p + 1) := by
    have hq : 0 < p / (p - 1) := by positivity
    rw [sub_zero, show p + 2 = (p + 1) + 1 by ring, Real.rpow_add_one hq.ne']
    field_simp
  rw [hval] at h
  have h1 := (Metric.tendsto_nhds.1 h) ε hε
  rw [eventually_inf_principal, eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  refine ⟨R, fun a b ha hab => ?_⟩
  have := hR (b / a) hab (a, b) rfl ha
  simpa [Real.dist_eq] using this

end HardyInterval
