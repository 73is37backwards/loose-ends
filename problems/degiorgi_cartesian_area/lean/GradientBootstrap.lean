module

public import problems.degiorgi_cartesian_area.lean.GradientBootstrapBounds
public import problems.degiorgi_cartesian_area.lean.GradientBootstrapGN

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

/-- Only ordinary analytic inputs: global linear Neumann estimates,
usual weak Sobolev product and affine change of variables, and the classical
unit-ball Gagliardo--Nirenberg inequality (Nirenberg, 1959, Lecture II,
Theorem (2.2)/(2.3), Remark 5). No small-gradient nonlinear estimate or
localized PDE estimate is assumed. The actual cutoff construction, localized
strong trace bound, absorption and bootstrap are proved in the imported modules. -/
structure GradientAnalyticInputs (n k : ℕ) (p : ℝ≥0∞) (C : ℝ) : Prop where
  globalBounds : GlobalNeumannBounds n k p C
  products : SobolevProductInputs n k p
  scaling : GradientBootstrapScalingInputs n k p
  gn : UnitGN n k p C

/-- Uniform amplitude-one gradient estimate on *all* ball radii. -/
theorem normalized_uniform_gradient {n k : ℕ} {p : ℝ≥0∞} {C : ℝ}
    (inputs : GradientAnalyticInputs n k p C) (hn : 0<n)
    (hp : 2≤p) (hpn : (n:ℝ≥0∞)<p) (hpt : p≠⊤) (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧
      ∀ (c : DomainPoint n) (R e : ℝ), 0<R → 0≤e → e≤1 → C*e≤1/4 →
      ∀ (u : SobolevField n k) (H : DomainPoint n→HessMat n k),
        NeumannState c R p u H →
        (∀ x∈closedBall c R, ‖u.value x‖≤1) →
        (∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖≤1+e*‖H x‖) →
        ∀ x∈closedBall c R, ‖u.grad x‖≤K := by
  have hp1 : 1≤p := (by norm_num : (1:ℝ≥0∞)≤2).trans hp
  have hp0 : p≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2) hp)
  have hpr : 0<p.toReal := ENNReal.toReal_pos hp0 hpt
  have hnr : (n:ℝ)<p.toReal := by
    have hh := (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top n) hpt).mpr hpn
    simpa using hh
  have hα : 0≤1-(n:ℝ)/p.toReal := by
    have hh := (div_lt_one hpr).2 hnr
    linarith
  have ha0 : 0<gnExponent n p := by
    unfold gnExponent
    positivity [show 0<2-(n:ℝ)/p.toReal by linarith]
  have ha1 : gnExponent n p <1 := by
    unfold gnExponent
    have hh := (div_lt_one hpr).2 hnr
    have hd : 0<2-(n:ℝ)/p.toReal := by linarith
    exact (div_lt_one hd).2 (by linarith)
  obtain ⟨CC,hCC,hcut⟩ := local_neumann_cutoff_exists n
  obtain ⟨V,hV,hlocal⟩ := localIndicator_bound n hp0 hpt
  obtain ⟨V1,hV1,hunit⟩ := unit_source_bound n hp0 hpt
  let L := 2*C*(1+2*((n:ℝ)+1)*(((k*n*n:ℕ):ℝ)+1)*CC)*V
  have hL : 0≤L := by dsimp [L]; positivity
  obtain ⟨K2,hK2,hboot⟩ := sublinear_bootstrap_bound (C:=C) (L:=L) (a:=gnExponent n p)
    hC.le hL ha0 ha1
  let K := max (C*(2*C*V1+V1)) K2
  refine ⟨K,lt_of_lt_of_le hK2 (le_max_right _ _),?_⟩
  intro c R e hR he he1 hCe u H hu hSmall hPDE
  by_cases hr : R≤1
  · intro x hx
    exact (normalized_small_ball inputs.globalBounds hC hp1 hα hV1 hunit c hR hr he he1 hCe
      u H hu hPDE x hx).trans (le_max_left _ _)
  · have hR1 : 1≤R := le_of_lt (lt_of_not_ge hr)
    have hcont : ContinuousOn (fun x => ‖u.grad x‖) (closedBall c R) := hu.2.2.2.1.norm
    obtain ⟨x0,hx0,hmax⟩ := (isCompact_closedBall c R).exists_isMaxOn
      ⟨c,mem_closedBall_self hR.le⟩ hcont
    let S := ‖u.grad x0‖
    have hS : 0≤S := norm_nonneg _
    have hGrad : ∀ x∈closedBall c R, ‖u.grad x‖≤S := fun x hx => hmax hx
    obtain ⟨cut⟩ := hcut c R hR1 x0 hx0
    obtain ⟨hw,hH⟩ := localized_hessian_bound inputs.globalBounds inputs.products hC hp1 hCC hV hlocal
      hR cut he he1 hCe hS u H hu hSmall hGrad hPDE
    let w := cutoffField cut.χ u
    let J := cutoffHess cut.χ u H
    have hwSmall : ∀ x∈closedBall c R, ‖w.value x‖≤1 := by
      intro x hx
      change ‖cut.χ x • u.value x‖≤1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cut.range x).1]
      exact (mul_le_mul (cut.range x).2 (hSmall x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hGN := gn_large_ball inputs.scaling inputs.gn hpn hpt c hR1 hC.le w J hw hwSmall x0 hx0
    rw [show w.grad x0 = u.grad x0 from cutoff_gradient_center cut u] at hGN
    have hH0 : 0≤normP c R p J := ENNReal.toReal_nonneg
    have hHB : normP c R p J≤L*(1+S) := hH
    have hpow := Real.rpow_le_rpow hH0 hHB ha0.le
    have hSest : S≤C*(1+(L*(1+S))^(gnExponent n p)) :=
      hGN.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) hC.le)
    exact fun x hx => (hGrad x hx).trans ((hboot S hS hSest).trans (le_max_right _ _))

/-- The uniform all-data small-gradient estimate, with the exact √σ factor,
valid for actual Sobolev/continuous representatives on every closed ball.
The proof starts from the strong trace inequality and derives the entire
radius-independent estimate; that estimate is not a premise. -/
theorem uniform_gradient_bound {n k : ℕ} {p : ℝ≥0∞} {C : ℝ}
    (inputs : GradientAnalyticInputs n k p C) (hn : 0<n)
    (hp : 2≤p) (hpn : (n:ℝ≥0∞)<p) (hpt : p≠⊤) (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧
      ∀ (c : DomainPoint n) (R σ e : ℝ), 0<R → 0<σ → 0≤e → e≤1 → C*e≤1/4 →
      ∀ (u : SobolevField n k) (H : DomainPoint n→HessMat n k),
        NeumannState c R p u H →
        (∀ x∈closedBall c R, ‖u.value x‖≤σ) →
        (∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖≤1+e*‖H x‖) →
        ∀ x∈closedBall c R, ‖u.grad x‖≤K*Real.sqrt σ := by
  obtain ⟨K,hK,hnorm⟩ := normalized_uniform_gradient inputs hn hp hpn hpt hC
  refine ⟨K,hK,?_⟩
  intro c R σ e hR hσ he he1 hCe u H hu hSmall hpde
  obtain ⟨hU,hUb,hPDE⟩ := normalized_state inputs.scaling c hR hσ u H hu hSmall hpde
  have hr : 0<R/Real.sqrt σ := div_pos hR (Real.sqrt_pos.2 hσ)
  exact normalized_gradient_imp c hσ u
    (hnorm 0 (R/Real.sqrt σ) e hr he he1 hCe _ _ hU hUb hPDE)

#print axioms local_neumann_cutoff_exists
#print axioms localized_trace_estimate
#print axioms localized_hessian_bound
#print axioms uniform_gradient_bound

end
end DeGiorgiCartesian
