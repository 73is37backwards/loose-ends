module

public import problems.zelinsky_ancestor_density.lean.LimitGrowth

@[expose] public section

open Real Nat Filter Finset
open scoped Topology
namespace ZelinskyAncestor
theorem error_explicit (X:ℕ) (hX:0 < X) : error X≤4*(X:ℝ)/cutoffB X := by
  have hb : 0 < cutoffB X := iterSqrt_pos hX
  have hB : cutoffB X≤X.sqrt := by
    unfold cutoffB; simp only [iterSqrt]
    exact (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  have hSQ : cutoffB X*X.sqrt≤X :=
    (Nat.mul_le_mul_right _ hB).trans (Nat.sqrt_le _)
  have hSR : (cutoffB X:ℝ)*(X.sqrt:ℝ)≤X := by exact_mod_cast hSQ
  have hbp : (0:ℝ) < cutoffB X := by exact_mod_cast hb
  have hS : (X.sqrt:ℝ)≤(X:ℝ)/cutoffB X := by
    apply (le_div_iff₀ hbp).2
    simpa [mul_comm] using hSR
  have hh : (cutoffB X:ℝ)≤(2:ℝ)^cutoffE X := by
    have H := cutoff_bad_E X
    have h : cutoffB X≤(cutoffB X)^2 := by nlinarith
    exact_mod_cast h.trans H.le
  have hE := div_le_div_of_nonneg_left (show 0≤(X:ℝ) by positivity) hbp hh
  unfold error
  calc
    _ ≤ 2*((X:ℝ)/cutoffB X)+(X:ℝ)/cutoffB X+(X:ℝ)/cutoffB X := by gcongr
    _ = _ := by ring

theorem error_eventual (C1:ℝ) : ∀ᶠ X:ℕ in atTop,
    error X≤base X/(scaleT (lam C1 X):ℝ)^18 := by
  have hh := log_power_bound 19 (1/8) 8 (by norm_num) (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop.eventually hh
  filter_upwards [hNat,eventual_hypotheses C1] with X hloggrowth h
  obtain ⟨hx,_,_,ht,hL,htL⟩ := h
  have hp : (0:ℝ) < X := by positivity
  have hLX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLC : 1≤L X := (le_max_left _ _).trans hL
  have htR : (0:ℝ) < scaleT (lam C1 X) := by exact_mod_cast (show 0 < scaleT (lam C1 X) by omega)
  have hLlog : L X≤Real.log X := Real.log_le_self hLX.le
  have hlog1 : 1≤Real.log X := hLC.trans hLlog
  have hsq : Real.sqrt (Real.log X)≤Real.log X := Real.sqrt_le_self_iff.mpr (Or.inr hlog1)
  have hBpos : 0 < cutoffB X := iterSqrt_pos (by omega)
  have hBp : (0:ℝ) < cutoffB X := by exact_mod_cast hBpos
  have hb8 : X < (cutoffB X+1)^8 := by simpa [cutoffB] using (iterSqrt_bounds 3 X).2
  have hb8r : (X:ℝ)≤(2*(cutoffB X:ℝ))^8 := by
    have ha : (cutoffB X:ℝ)+1≤2*(cutoffB X:ℝ) := by
      have hh : (1:ℝ)≤cutoffB X := by exact_mod_cast hBpos
      linarith
    have hb : (X:ℝ) < ((cutoffB X:ℝ)+1)^8 := by exact_mod_cast hb8
    exact hb.le.trans (pow_le_pow_left₀ (by positivity) ha _)
  have hroot : (X:ℝ)^(1/8:ℝ)≤2*(cutoffB X:ℝ) := by
    have h := Real.rpow_le_rpow hp.le hb8r (by norm_num : 0≤(1/8:ℝ))
    rw [←Real.rpow_natCast_mul (by positivity)] at h
    norm_num at h
    exact h
  have hpow : 4*Real.sqrt (Real.log X)*(scaleT (lam C1 X):ℝ)^18≤cutoffB X := by
    have hh := pow_le_pow_left₀ htR.le (htL.trans hLlog) 18
    calc
      _ ≤ 4*Real.log X*(Real.log X)^18 := by gcongr
      _ = 4*(Real.log X)^19 := by ring
      _ ≤ _ := by linarith
  apply (error_explicit X (by omega)).trans
  unfold base
  rw [div_div]
  apply (div_le_div_iff₀ hBp (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right hpow hp.le]
#print axioms error_eventual
end ZelinskyAncestor
