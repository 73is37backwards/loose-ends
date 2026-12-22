module

public import problems.zelinsky_ancestor_density.lean.FinalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Real Filter
open scoped Topology
namespace ZelinskyAncestor
theorem log_power_bound (n:ℕ) (r c:ℝ) (hr:0 < r) (hc:0 < c) :
    ∀ᶠ x:ℝ in atTop, c*(Real.log x)^n≤x^r := by
  have hh := (isLittleO_log_rpow_rpow_atTop (n:ℝ) hr).def (show 0 < 1/c by positivity)
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with x hx h1
  have hp : 0≤Real.log x := Real.log_nonneg h1
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hp _),Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  have hh' := mul_le_mul_of_nonneg_left hx hc.le
  convert hh' using 1
  field_simp

theorem logX_tendsto : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem L_tendsto : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp logX_tendsto

theorem lam_tendsto (C1:ℝ) : Tendsto (lam C1) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp L_tendsto (2*b-C1)
  exact ⟨N,fun X hX => by have := hN X hX; unfold lam;linarith⟩

theorem t_tendsto (C1:ℝ) : Tendsto (fun X=>scaleT (lam C1 X)) atTop atTop :=
  scaleT_tendsto.comp (lam_tendsto C1)

theorem eventual_hypotheses (C1:ℝ) :
    ∀ᶠ X:ℕ in atTop, 4≤X ∧ 0≤Real.log (Real.log X/2)+C1 ∧ 0≤lam C1 X ∧
      2≤scaleT (lam C1 X) ∧ max 1 C1≤L X ∧ (scaleT (lam C1 X):ℝ)≤L X := by
  have hA := (t_tendsto C1).eventually_ge_atTop 2
  have hB := L_tendsto.eventually_ge_atTop (max 1 C1)
  have hC := (lam_tendsto C1).eventually_ge_atTop 0
  have hlog2 : Tendsto (fun X:ℕ=>Real.log X/2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp logX_tendsto (2*b)
    exact ⟨N,fun X hX=>by have := hN X hX;linarith⟩
  have hD := (Real.tendsto_log_atTop.comp hlog2).eventually_ge_atTop (-C1)
  filter_upwards [hA,hB,hC,hD,eventually_ge_atTop 4] with X ht hL hl hh hx
  have hscale := scaleT_bounds hl (by omega : 1≤scaleT (lam C1 X))
  have htR : (1:ℝ)≤scaleT (lam C1 X) := by exact_mod_cast (show 1≤scaleT (lam C1 X) by omega)
  have htP : (scaleT (lam C1 X):ℝ)≤(scaleT (lam C1 X):ℝ)^16 := by
    simpa using pow_le_pow_right₀ htR (show 1≤16 by decide)
  have hL1 : 1≤L X := (le_max_left _ _).trans hL
  have hLC : C1≤L X := (le_max_right _ _).trans hL
  change -C1≤Real.log (Real.log X/2) at hh
  refine ⟨hx,by linarith,hl,ht,hL,?_⟩
  have h := hscale.1
  change 2*(scaleT (lam C1 X):ℝ)^16≤(L X+C1)/2 at h
  linarith
end ZelinskyAncestor
