module
public import problems.kucheriaviy_log_density.lean.MovingSubcriticalCore
public import problems.kucheriaviy_log_density.lean.SupercriticalNear
public import problems.kucheriaviy_log_density.lean.CriticalLimit

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter
open scoped Topology

/-- The arithmetic floor-log and real base-two logarithm have the same
divergent-scale test. This permits the final phase statements to use the
source's real logarithmic parameter. -/
theorem dyad_scale_atTop (a : ℕ→ℝ)
    (h : Tendsto (fun N=>L N*a N) atTop atTop) :
    Tendsto (fun N=>(dyad N:ℝ)*a N) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hr : ∀ᶠ N in atTop, (1/2:ℝ)<(dyad N:ℝ)/L N :=
    (tendsto_order.1 dyadicIndex_ratio).1 _ (by norm_num)
  filter_upwards [hr,L_atTop.eventually_gt_atTop 0,h.eventually_ge_atTop (max 0 (2*b))] with N hRat hL hb
  have hnon : 0≤L N*a N := (le_max_left _ _).trans hb
  have h1 := mul_le_mul_of_nonneg_right hRat.le hnon
  have h2 : (2*b)≤L N*a N := (le_max_right _ _).trans hb
  have he : (dyad N:ℝ)/L N*(L N*a N)=(dyad N:ℝ)*a N := by field_simp [hL.ne']
  rw [he] at h1
  linarith

/-- Fill arbitrary finitely many out-of-range parameter values without changing
any asymptotic statement on the subcritical side. -/
def subcriticalCompletion (z : ℕ→ℝ) (N : ℕ) : ℝ :=
  if 0<z N ∧ z N<2 then z N else 1

theorem subcriticalCompletion_pos (z : ℕ→ℝ) (N : ℕ) : 0<subcriticalCompletion z N := by
  unfold subcriticalCompletion
  split
  next h => exact h.1
  next => norm_num

theorem subcriticalCompletion_lt_two (z : ℕ→ℝ) (N : ℕ) : subcriticalCompletion z N<2 := by
  unfold subcriticalCompletion
  split
  next h => exact h.2
  next => norm_num

theorem subcriticalCompletion_eq {z : ℕ→ℝ}
    (hz : ∀ᶠ N in atTop,0<z N ∧ z N<2) : subcriticalCompletion z =ᶠ[atTop] z := by
  filter_upwards [hz] with N hN
  simp [subcriticalCompletion,hN]

theorem Dz_supercritical_near_log (z : ℕ→ℝ) (rs : RosserSchoenfeldBounds)
    (hz : ∀ᶠ N in atTop,2<z N) (hzlim : Tendsto z atTop (𝓝 2))
    (ha : Tendsto (fun N=>L N*Real.log (z N/2)) atTop atTop) :
    Tendsto (fun N=>Dz (z N) N/(1-(z N/2)⁻¹)) atTop (𝓝 1) ∧
    Tendsto (fun N=>(z N/2)*(1-Dz (z N) N)) atTop (𝓝 1) :=
  Dz_supercritical_near z rs hz hzlim (dyad_scale_atTop _ ha)

end
end Kucheriaviy
