module
public import problems.kucheriaviy_log_density.lean.CriticalNumerator
public import problems.kucheriaviy_log_density.lean.MassDensityIdentity

public import problems.kucheriaviy_log_density.lean.MovingPhaseScales
public import problems.kucheriaviy_log_density.lean.BoundedPoissonPhase
public import problems.kucheriaviy_log_density.lean.ActualNormalPhases

@[expose] public section

namespace Kucheriaviy
open Filter
open scoped Topology

/-- Full finite critical-window crossover for the literal maximum in the source.
The two analytic inputs are Kucheriaviy (2026) Lemmas 6.2 and 7.1, the latter
being the reciprocal Mertens product bound from Rosser–Schoenfeld Theorem 8.
All finite optimization, uniform approximation, and limiting steps are proved above. -/
theorem critical_window_Dz {z : ℕ→ℝ} {a c M : ℝ} (hz : ∀ N,0<z N) (hc : 0<c) (hM : 0<M)
    (hScale : Tendsto (fun N : ℕ => L N*Real.log (z N/2)) atTop (𝓝 a))
    (hS : Tendsto (fun N : ℕ => totalWeight 2 N/(L N)^3) atTop (𝓝 c))
    (hMertens : ∀ᶠ N : ℕ in atTop, mertensProduct N≤M*Real.log (N:ℝ)) :
    Tendsto (fun N : ℕ => L N*Dz (z N) N) atTop (𝓝 (max a 0+1/criticalIntegral a)) := by
  have ha : Tendsto (criticalScale z) atTop (𝓝 a) := by
    have h := dyadicIndex_ratio.mul hScale
    simp only [one_mul] at h
    apply h.congr'
    filter_upwards [L_atTop.eventually (eventually_gt_atTop (0:ℝ))] with N hL
    unfold criticalScale dyad
    field_simp [hL.ne']
  have hO := odd2_asymptotic_dyad hc hS
  obtain ⟨C,hC,hbig⟩ := odd_large_weight_O_cubic_from_bound hM hMertens
  have h := (critical_window_dyad hz ha (show 0<3*c by positivity) hO hC hbig).div dyadicIndex_ratio (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [dyad_atTop.eventually (eventually_gt_atTop (0:ℕ)),L_atTop.eventually (eventually_gt_atTop (0:ℝ))] with N hK hL
  change (dyad N:ℝ)*maximumDensity (z N) N/((dyad N:ℝ)/(L N)) = _
  rw [maximumDensity_eq_Dz (hz N).le N]
  field_simp [hL.ne',show (dyad N:ℝ)≠0 by exact_mod_cast hK.ne']

end Kucheriaviy

namespace Kucheriaviy
noncomputable section
open Filter WeightedSperner
open scoped Topology

/-- Bounded Poisson regime: including ℓ=0, allowing arbitrary early weights. -/
theorem moving_phase_poisson (rs : RosserSchoenfeldBounds) (z : ℕ→ℝ)
    {ell : ℝ} (hell : 0≤ell) (hz : ∀ᶠ N in atTop,0<z N)
    (hfinite : Tendsto (fun N=>z N*logLogN N) atTop (𝓝 ell)) :
    Tendsto (fun N=>Dz (z N) N) atTop (𝓝 (poissonPeak ell)) := by
  have hz0 := bounded_loglog_weight_tendsto_zero hfinite
  have hsub : ∀ᶠ N in atTop,0<z N ∧ z N<2 := by
    filter_upwards [hz,(tendsto_order.1 hz0).2 2 (by norm_num)] with N hp htwo
    exact ⟨hp,htwo⟩
  let w := subcriticalCompletion z
  have he : w=ᶠ[atTop]z := subcriticalCompletion_eq hsub
  have hf : Tendsto (fun N=>w N*logLogN N) atTop (𝓝 ell) := by
    apply hfinite.congr'
    filter_upwards [he] with N h
    rw [h]
  apply (Dz_subcritical_bounded_poisson rs w hell (subcriticalCompletion_pos z)
    (subcriticalCompletion_lt_two z) hf).congr'
  filter_upwards [he] with N h
  rw [h]

/-- For diverging mean and vanishing geometric crossover parameter, the
relative asymptotic is 1-z/2. -/
theorem moving_phase_lambda_zero (rs : RosserSchoenfeldBounds) (z : ℕ→ℝ)
    (hz : ∀ᶠ N in atTop,0<z N ∧ z N<2)
    (hA : Tendsto (fun N=>L N*(1-z N/2)) atTop atTop)
    (hZT : Tendsto (fun N=>z N*logLogN N) atTop atTop)
    (hLam : Tendsto (fun N=>(1-z N/2)*subcriticalSigma z N) atTop (𝓝 0)) :
    Tendsto (fun N=>Dz (z N) N/(1-z N/2)) atTop (𝓝 1) := by
  let w := subcriticalCompletion z
  have he : w=ᶠ[atTop]z := subcriticalCompletion_eq hz
  have hwA : Tendsto (fun N=>L N*(1-w N/2)) atTop atTop := by
    apply hA.congr'
    filter_upwards [he] with N h
    rw [h]
  have hwZT : Tendsto (fun N=>w N*logLogN N) atTop atTop := by
    apply hZT.congr'
    filter_upwards [he] with N h
    rw [h]
  have hwLam : Tendsto (fun N=>(1-w N/2)*subcriticalSigma w N) atTop (𝓝 0) := by
    apply hLam.congr'
    filter_upwards [he] with N h
    simp [subcriticalSigma,h]
  apply (subcritical_lambda_zero rs w (subcriticalCompletion_pos z)
    (subcriticalCompletion_lt_two z) (dyad_scale_atTop _ hwA) hwZT hwLam).congr'
  filter_upwards [he] with N h
  rw [h]

/-- Nonzero finite crossover parameter: the normal–exponential convolution
peak at inverse rate 1/λ. -/
theorem moving_phase_lambda_finite (rs : RosserSchoenfeldBounds)
    (hLLT : PoissonLocalLimit) (z : ℕ→ℝ)
    (hz : ∀ᶠ N in atTop,0<z N ∧ z N<2)
    (hA : Tendsto (fun N=>L N*(1-z N/2)) atTop atTop)
    (hZT : Tendsto (fun N=>z N*logLogN N) atTop atTop)
    {lam : ℝ} (hlam : 0<lam)
    (hLam : Tendsto (fun N=>(1-z N/2)*subcriticalSigma z N) atTop (𝓝 lam)) :
    Tendsto (fun N=>subcriticalSigma z N*Dz (z N) N) atTop (𝓝 (normalPeak (1/lam))) := by
  let w := subcriticalCompletion z
  have he : w=ᶠ[atTop]z := subcriticalCompletion_eq hz
  have hwA : Tendsto (fun N=>L N*(1-w N/2)) atTop atTop := by
    apply hA.congr'
    filter_upwards [he] with N h
    rw [h]
  have hwZT : Tendsto (fun N=>w N*logLogN N) atTop atTop := by
    apply hZT.congr'
    filter_upwards [he] with N h
    rw [h]
  have hwLam : Tendsto (fun N=>(1-w N/2)*subcriticalSigma w N) atTop (𝓝 lam) := by
    apply hLam.congr'
    filter_upwards [he] with N h
    simp [subcriticalSigma,h]
  apply (subcritical_lambda_finite rs hLLT w (subcriticalCompletion_pos z)
    (subcriticalCompletion_lt_two z) (dyad_scale_atTop _ hwA) hwZT hlam hwLam).congr'
  filter_upwards [he] with N h
  simp [subcriticalSigma,h]

/-- Diverging crossover parameter: the ordinary Gaussian peak. -/
theorem moving_phase_lambda_infinite (rs : RosserSchoenfeldBounds)
    (hLLT : PoissonLocalLimit) (z : ℕ→ℝ)
    (hz : ∀ᶠ N in atTop,0<z N ∧ z N<2)
    (hA : Tendsto (fun N=>L N*(1-z N/2)) atTop atTop)
    (hZT : Tendsto (fun N=>z N*logLogN N) atTop atTop)
    (hLam : Tendsto (fun N=>(1-z N/2)*subcriticalSigma z N) atTop atTop) :
    Tendsto (fun N=>subcriticalSigma z N*Dz (z N) N) atTop (𝓝 ((Real.sqrt (2*Real.pi))⁻¹)) := by
  let w := subcriticalCompletion z
  have he : w=ᶠ[atTop]z := subcriticalCompletion_eq hz
  have hwA : Tendsto (fun N=>L N*(1-w N/2)) atTop atTop := by
    apply hA.congr'
    filter_upwards [he] with N h
    rw [h]
  have hwZT : Tendsto (fun N=>w N*logLogN N) atTop atTop := by
    apply hZT.congr'
    filter_upwards [he] with N h
    rw [h]
  have hwLam : Tendsto (fun N=>(1-w N/2)*subcriticalSigma w N) atTop atTop := by
    apply hLam.congr'
    filter_upwards [he] with N h
    simp [subcriticalSigma,h]
  apply (subcritical_lambda_infinite rs hLLT w (subcriticalCompletion_pos z)
    (subcriticalCompletion_lt_two z) (dyad_scale_atTop _ hwA) hwZT hwLam).congr'
  filter_upwards [he] with N h
  simp [subcriticalSigma,h]

/-- Original full finite critical window, with positivity only eventually. -/
theorem moving_phase_critical (z : ℕ→ℝ) {a c M : ℝ}
    (hz : ∀ᶠ N in atTop,0<z N) (hc : 0<c) (hM : 0<M)
    (hScale : Tendsto (fun N=>L N*Real.log (z N/2)) atTop (𝓝 a))
    (hS : Tendsto (fun N=>totalWeight 2 N/(L N)^3) atTop (𝓝 c))
    (hMertens : ∀ᶠ N in atTop,mertensProduct N≤M*Real.log (N:ℝ)) :
    Tendsto (fun N=>L N*Dz (z N) N) atTop (𝓝 (max a 0+1/criticalIntegral a)) := by
  let w : ℕ→ℝ := fun N=>if 0<z N then z N else 2
  have hw : ∀N,0<w N := by
    intro N; dsimp [w]; split
    next h => exact h
    next => norm_num
  have he : w=ᶠ[atTop]z := by
    filter_upwards [hz] with N h
    simp [w,h]
  have hwScale : Tendsto (fun N=>L N*Real.log (w N/2)) atTop (𝓝 a) := by
    apply hScale.congr'
    filter_upwards [he] with N h
    rw [h]
  apply (critical_window_Dz hw hc hM hwScale hS hMertens).congr'
  filter_upwards [he] with N h
  rw [h]

/-- The supercritical regime uniformly away from the critical value two. -/
theorem moving_phase_supercritical_away (z : ℕ→ℝ) {z₀ : ℝ} (hz₀ : 2<z₀)
    (hz : ∀ᶠ N in atTop,z₀≤z N) :
    Tendsto (fun N=>Dz (z N) N/(1-(z N/2)⁻¹)) atTop (𝓝 1) ∧
    Tendsto (fun N=>(z N/2)*(1-Dz (z N) N)) atTop (𝓝 1) :=
  Dz_supercritical_away z id tendsto_id hz₀ hz

/-- The supercritical side approaching two outside the finite critical window. -/
theorem moving_phase_supercritical_near (z : ℕ→ℝ) (rs : RosserSchoenfeldBounds)
    (hz : ∀ᶠ N in atTop,2<z N) (hzlim : Tendsto z atTop (𝓝 2))
    (ha : Tendsto (fun N=>L N*Real.log (z N/2)) atTop atTop) :
    Tendsto (fun N=>Dz (z N) N/(1-(z N/2)⁻¹)) atTop (𝓝 1) ∧
    Tendsto (fun N=>(z N/2)*(1-Dz (z N) N)) atTop (𝓝 1) :=
  Dz_supercritical_near_log z rs hz hzlim ha

end
end Kucheriaviy
