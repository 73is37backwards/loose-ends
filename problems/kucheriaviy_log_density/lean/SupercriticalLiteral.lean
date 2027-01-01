module
public import problems.kucheriaviy_log_density.lean.SupercriticalLimits
public import problems.kucheriaviy_log_density.lean.MassDensityIdentity

@[expose] public section
open Filter
open scoped Topology
namespace Kucheriaviy

theorem Dz_supercritical_limits {ι : Type*} {l : Filter ι} (z : ι→ℝ) (N : ι→ℕ)
    (hz : ∀ᶠ i in l, 2<z i) (hN : ∀ᶠ i in l, 0<N i)
    (hx : Tendsto (fun i => oddWeightSum (z i) (N i) / maximumMass (z i) (N i)) l (𝓝 0)) :
    Tendsto (fun i => Dz (z i) (N i)/(1-(z i/2)⁻¹)) l (𝓝 1) ∧
    Tendsto (fun i => (z i/2)*(1-Dz (z i) (N i))) l (𝓝 1) := by
  obtain ⟨h1,h2⟩ := supercritical_limits z N hz hN hx
  constructor
  · apply h1.congr'
    filter_upwards [hz] with i hi
    rw [Dz_eq_maximumDensity (by linarith : 0≤z i)]
  · apply h2.congr'
    filter_upwards [hz] with i hi
    rw [Dz_eq_maximumDensity (by linarith : 0≤z i)]

/-- The supercritical asymptotic and relative complementary mass hold
uniformly on every interval bounded away from 2, including z tending to infinity. -/
theorem Dz_supercritical_away {ι : Type*} {l : Filter ι} (z : ι→ℝ) (N : ι→ℕ)
    (hN : Tendsto N l atTop) {z₀ : ℝ} (hz₀ : 2<z₀)
    (hz : ∀ᶠ i in l, z₀≤z i) :
    Tendsto (fun i => Dz (z i) (N i)/(1-(z i/2)⁻¹)) l (𝓝 1) ∧
    Tendsto (fun i => (z i/2)*(1-Dz (z i) (N i))) l (𝓝 1) := by
  apply Dz_supercritical_limits z N
  · filter_upwards [hz] with i hi
    exact hz₀.trans_le hi
  · filter_upwards [(tendsto_atTop.1 hN) 1] with i hi
    omega
  · exact supercritical_away_ratio_zero z N hN hz₀ hz

theorem Dz_supercritical_near_from_cutoff {ι : Type*} {l : Filter ι}
    (z : ι→ℝ) (N j : ι→ℕ)
    (hz : ∀ᶠ i in l, 2<z i) (hN : ∀ᶠ i in l, 0<N i)
    (hcut : Tendsto (fun i => oddWeightSum (z i) (N i/2^j i) /
      oddWeightSum (z i) (N i)) l (𝓝 1))
    (hpow : Tendsto (fun i => (z i/2)^j i) l atTop) :
    Tendsto (fun i => Dz (z i) (N i)/(1-(z i/2)⁻¹)) l (𝓝 1) ∧
    Tendsto (fun i => (z i/2)*(1-Dz (z i) (N i))) l (𝓝 1) :=
  Dz_supercritical_limits z N hz hN (supercritical_near_ratio_zero z N j hz hN hcut hpow)
end Kucheriaviy
