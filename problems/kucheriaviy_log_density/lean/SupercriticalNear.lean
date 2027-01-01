module
public import problems.kucheriaviy_log_density.lean.SupercriticalLiteral
public import problems.kucheriaviy_log_density.lean.AdaptiveDyad
public import problems.kucheriaviy_log_density.lean.OddProductLimits
public import problems.kucheriaviy_log_density.lean.RoughShellLimit
@[expose] public section
open Filter
open scoped Topology
namespace Kucheriaviy

/-- On the supercritical side approaching two outside the critical window,
the mass ratio has the sharp asymptotic. The only analytic premise is the
published Rosser–Schoenfeld prime-sum estimate used by the odd truncation. -/
theorem Dz_supercritical_near (z : ℕ→ℝ) (rs : RosserSchoenfeldBounds)
    (hz : ∀ᶠ N in atTop, 2<z N) (hzlim : Tendsto z atTop (𝓝 2))
    (ha : Tendsto (fun N => (dyad N:ℝ)*Real.log (z N/2)) atTop atTop) :
    Tendsto (fun N => Dz (z N) N/(1-(z N/2)⁻¹)) atTop (𝓝 1) ∧
    Tendsto (fun N => (z N/2)*(1-Dz (z N) N)) atTop (𝓝 1) := by
  let a (N : ℕ) := (dyad N:ℝ)*Real.log (z N/2)
  let t (N : ℕ) := adaptiveT (dyad N) (a N)
  let j (N : ℕ) := dyadCutJ N (t N)
  have hL : Tendsto dyad atTop atTop := dyad_tendsto_atTop tendsto_id
  have ht : Tendsto t atTop atTop := adaptiveT_tendsto hL ha
  have hLt : ∀ᶠ N in atTop, (t N)^4≤dyad N :=
    Eventually.of_forall fun N => adaptive_four_le_L _ _
  let w (N : ℕ) := min (max (z N) 0) (5/2)
  have hw0 : ∀ N, 0≤w N := fun N => le_min (le_max_right _ _) (by norm_num)
  have hw2 : ∀ N, w N≤5/2 := fun _ => min_le_right _ _
  have hw : w =ᶠ[atTop] z := by
    filter_upwards [hz,(tendsto_order.1 hzlim).2 (5/2) (by norm_num)] with N hN hN'
    dsimp [w]
    rw [max_eq_left (by linarith : 0≤z N), min_eq_left hN'.le]
  have hR := dyadic_roughMass_ratio_limit rs id t (fun N=>2*dyadCutJ N (t N)) w
    (Eventually.of_forall fun N=>⟨hw0 N,hw2 N⟩) ht hLt
    (Eventually.of_forall fun _=>le_rfl)
  have hcutw := dyadic_odd_ratio_one_from_rough w t j rs hw0 hw2 ht hLt
    (Eventually.of_forall fun _=>le_rfl) hR
  have hcut : Tendsto (fun N=>oddWeightSum (z N) (N/2^j N)/oddWeightSum (z N) N) atTop (𝓝 1) := by
    apply hcutw.congr'
    filter_upwards [hw] with N h
    rw [h]
  have hp : Tendsto (fun N=>(z N/2)^j N) atTop atTop :=
    adaptive_supercritical_power hL (hz.mono fun N h=>by linarith) ha
  exact Dz_supercritical_near_from_cutoff z id j hz
    ((eventually_ge_atTop (1:ℕ)).mono (fun N h=>by exact h)) hcut hp

end Kucheriaviy
