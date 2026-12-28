module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Filter Topology
open scoped ENNReal
namespace HardyCutoff

/-- Abstract cutoff argument for a uniform lower bound on mass. E and M represent
the energy and mass *after taking p-th roots*. A universal lower test inequality
is incompatible with a stronger constant since the additive error vanishes. -/
theorem bound_of_vanishing_error
    (C K d : ℝ) (M E err : ℝ → ℝ)
    (hd : 0 < d)
    (hm : ∀ᶠ L in atTop, d ≤ M L)
    (hlower : ∀ᶠ L in atTop, C * M L ≤ E L)
    (hupper : ∀ᶠ L in atTop, E L ≤ K * M L + err L)
    (herr : Tendsto err atTop (𝓝 0)) :
    C ≤ K := by
  by_contra! h
  have hp : 0 < C - K := sub_pos.mpr h
  have hb : ∀ᶠ L in atTop, d * (C - K) ≤ err L := by
    filter_upwards [hm, hlower, hupper] with L hM hE hU
    have hh := mul_le_mul_of_nonneg_right hM hp.le
    nlinarith
  have hh : d * (C - K) ≤ 0 := ge_of_tendsto herr hb
  exact (not_le_of_gt (mul_pos hd hp)) hh

/-- For p>1 the cutoff error A L^(1/p-1) tends to zero. -/
theorem p_error_tendsto_zero (p A : ℝ) (hp : 1 < p) :
    Tendsto (fun L : ℝ => A * L ^ (1 / p - 1)) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have h : 0 < 1 - 1 / p := by
    have h' : (1 : ℝ) / p < 1 := (div_lt_iff₀ hp0).2 (by simpa using hp)
    linarith
  have hh := tendsto_rpow_neg_atTop h
  have heq : -(1 - 1 / p) = 1 / p - 1 := by ring
  rw [heq] at hh
  simpa only [mul_zero] using (tendsto_const_nhds (x := A)).mul hh

/-- A p>1 cutoff error bounded by the standard power-decay expression suffices. -/
theorem p_cutoff_bound
    (p A C K d : ℝ) (M E err : ℝ → ℝ)
    (hp : 1 < p) (hd : 0 < d)
    (hm : ∀ᶠ L in atTop, d ≤ M L)
    (hlower : ∀ᶠ L in atTop, C * M L ≤ E L)
    (hupper : ∀ᶠ L in atTop, E L ≤ K * M L + err L)
    (herr : ∀ᶠ L in atTop, err L ≤ A * L ^ (1 / p - 1)) :
    C ≤ K := by
  apply bound_of_vanishing_error C K d M E
    (fun L => A * L ^ (1 / p - 1)) hd hm hlower
  · filter_upwards [hupper, herr] with L hE hR
    linarith
  · exact p_error_tendsto_zero p A hp

/-- If the masses tend to infinity, a uniformly bounded absolute cutoff error
is also negligible relative to the mass. -/
theorem bound_of_unbounded_mass
    (C K B : ℝ) (M E err : ℝ → ℝ)
    (hm : Tendsto M atTop atTop)
    (hlower : ∀ᶠ L in atTop, C * M L ≤ E L)
    (hupper : ∀ᶠ L in atTop, E L ≤ K * M L + err L)
    (herr : ∀ᶠ L in atTop, err L ≤ B) :
    C ≤ K := by
  by_contra! h
  have hp : 0 < C - K := sub_pos.mpr h
  have hM : ∀ᶠ L in atTop, B / (C - K) < M L :=
    hm.eventually (eventually_gt_atTop _)
  have hc : ∀ᶠ L : ℝ in atTop, False := by
    filter_upwards [hM, hlower, hupper, herr] with L hM hE hU hR
    have hh : B < M L * (C - K) := (div_lt_iff₀ hp).mp hM
    nlinarith
  exact hc.exists.elim fun _ hF => hF

/-- Endpoint p=1: the error is bounded by A/L times the annular mass.
Either finite total mass gives a uniform annular-mass bound, or divergent
cutoff mass absorbs the bounded error given by the linear annular estimate. -/
theorem endpoint_cutoff_bound
    (A B C K d : ℝ) (M E err outer : ℝ → ℝ)
    (hA : 0 ≤ A) (hd : 0 < d)
    (hm : ∀ᶠ L in atTop, d ≤ M L)
    (hlower : ∀ᶠ L in atTop, C * M L ≤ E L)
    (hupper : ∀ᶠ L in atTop, E L ≤ K * M L + err L)
    (herr : ∀ᶠ L in atTop, err L ≤ A / L * outer L)
    (houter : ∀ᶠ L in atTop, outer L ≤ B * L)
    (hcase : (∃ D : ℝ, ∀ᶠ L in atTop, outer L ≤ D) ∨
      Tendsto M atTop atTop) :
    C ≤ K := by
  have hL : ∀ᶠ L : ℝ in atTop, 0 < L := eventually_gt_atTop _
  rcases hcase with ⟨D, hD⟩ | hinf
  · apply bound_of_vanishing_error C K d M E
      (fun L => A * D * L⁻¹) hd hm hlower
    · filter_upwards [hL, hupper, herr, hD] with L hL hU hR hD
      have hh := mul_le_mul_of_nonneg_left hD (div_nonneg hA hL.le)
      have he : A / L * D = A * D * L⁻¹ := by ring
      rw [he] at hh
      linarith
    · simpa only [mul_zero] using
        (tendsto_const_nhds (x := A * D)).mul tendsto_inv_atTop_zero
  · apply bound_of_unbounded_mass C K (A * B) M E err hinf hlower hupper
    filter_upwards [hL, herr, houter] with L hL hR hO
    have hh := mul_le_mul_of_nonneg_left hO (div_nonneg hA hL.le)
    have he : A / L * (B * L) = A * B := by field_simp [ne_of_gt hL]
    rw [he] at hh
    exact hR.trans hh

/-- Minkowski and monotonicity for a weighted measure. The measure can, in
particular, be a density times Lebesgue measure. The pointwise split is left
explicit, so no regularity or derivative assertion about the actual test
functions is hidden here. -/
theorem weighted_minkowski_cutoff
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    (μ : MeasureTheory.Measure X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (e : X → V) (g h : X → ℝ)
    (hg : MeasureTheory.MemLp g p μ)
    (hh : MeasureTheory.MemLp h p μ)
    (hsplit : ∀ x, ‖e x‖ ≤ (g + h) x) :
    MeasureTheory.lpNorm e p μ ≤
      MeasureTheory.lpNorm g p μ + MeasureTheory.lpNorm h p μ := by
  calc
    _ ≤ MeasureTheory.lpNorm (g + h) p μ :=
      MeasureTheory.lpNorm_mono_real (hg.add hh) hsplit
    _ ≤ _ := MeasureTheory.lpNorm_add_le hg hp

/-- A monotone core mass controls the endpoint dichotomy without assuming
convergence of the cutoff mass. The outer bound may use a larger core radius,
represented by the arbitrary parameter map T. -/
theorem mass_dichotomy (core M outer T : ℝ → ℝ)
    (hmono : Monotone core)
    (hcore : ∀ᶠ L in atTop, core L ≤ M L)
    (houter : ∀ᶠ L in atTop, outer L ≤ core (T L)) :
    (∃ D : ℝ, ∀ᶠ L in atTop, outer L ≤ D) ∨ Tendsto M atTop atTop := by
  by_cases hb : ∃ D : ℝ, ∀ L, core L ≤ D
  · rcases hb with ⟨D, hD⟩
    exact Or.inl ⟨D, houter.mono fun L hL => hL.trans (hD (T L))⟩
  · right
    have hc : Tendsto core atTop atTop := hmono.tendsto_atTop_atTop (by
      push Not at hb
      intro b
      rcases hb b with ⟨L, hL⟩
      exact ⟨L, hL.le⟩)
    exact tendsto_atTop_mono' _ hcore hc

/-- Linear annular mass growth yields the p>1 power-decay bound. -/
theorem annular_power_error (p A B L m : ℝ)
    (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 0 < L) (hm : 0 ≤ m) (hmB : m ≤ B * L) :
    A / L * m ^ (1 / p) ≤ (A * B ^ (1 / p)) * L ^ (1 / p - 1) := by
  have hh := Real.rpow_le_rpow hm hmB (div_nonneg zero_le_one hp.le)
  calc
    _ ≤ A / L * (B * L) ^ (1 / p) :=
      mul_le_mul_of_nonneg_left hh (div_nonneg hA hL.le)
    _ = _ := by
      rw [Real.mul_rpow hB hL.le, Real.rpow_sub_one hL.ne']
      ring

/-- A p-root mass lower bound follows from a positive lower bound
on unrooted mass. -/
theorem positive_root_mass_lower (p c m : ℝ)
    (hp : 0 < p) (hc : 0 < c) (hm : c ≤ m) :
    0 < c ^ (1 / p) ∧ c ^ (1 / p) ≤ m ^ (1 / p) :=
  ⟨Real.rpow_pos_of_pos hc _, Real.rpow_le_rpow hc.le hm (div_nonneg zero_le_one hp.le)⟩

/-- Almost-everywhere variant, appropriate for gradients of Lipschitz cutoffs. -/
theorem weighted_minkowski_cutoff_ae
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    (μ : MeasureTheory.Measure X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (e : X → V) (g h : X → ℝ)
    (he : MeasureTheory.AEStronglyMeasurable e μ)
    (hg : MeasureTheory.MemLp g p μ)
    (hh : MeasureTheory.MemLp h p μ)
    (hsplit : ∀ᵐ x ∂μ, ‖e x‖ ≤ (g + h) x) :
    MeasureTheory.lpNorm e p μ ≤
      MeasureTheory.lpNorm g p μ + MeasureTheory.lpNorm h p μ := by
  calc
    _ ≤ MeasureTheory.lpNorm (g + h) p μ := by
      rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm]
      exact ENNReal.toReal_mono (hg.add hh).eLpNorm_ne_top
        (MeasureTheory.eLpNorm_mono_ae_real he hsplit)
    _ ≤ _ := MeasureTheory.lpNorm_add_le hg hp

end HardyCutoff

#print axioms HardyCutoff.bound_of_vanishing_error
#print axioms HardyCutoff.p_error_tendsto_zero
#print axioms HardyCutoff.p_cutoff_bound
#print axioms HardyCutoff.bound_of_unbounded_mass
#print axioms HardyCutoff.endpoint_cutoff_bound

#print axioms HardyCutoff.weighted_minkowski_cutoff

#print axioms HardyCutoff.mass_dichotomy
#print axioms HardyCutoff.annular_power_error
#print axioms HardyCutoff.positive_root_mass_lower

#print axioms HardyCutoff.weighted_minkowski_cutoff_ae

end AvkhadievHardyProblem8
