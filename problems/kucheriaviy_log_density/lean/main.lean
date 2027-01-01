module
public import problems.kucheriaviy_log_density.lean.CriticalNumerator
public import problems.kucheriaviy_log_density.lean.MassDensityIdentity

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
