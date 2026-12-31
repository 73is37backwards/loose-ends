module

public import problems.degiorgi_cartesian_area.lean.GradientBootstrapLp
public import problems.degiorgi_cartesian_area.lean.GradientBootstrapScaling

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

/-- Classical global Neumann estimates, for every ordinary W²,p Neumann field
on every ball, with no nonlinear solution or smallness assumption. These
are unit-ball Poisson estimates and the Sobolev embedding, followed by
dilation: Grisvard, Elliptic Problems in Nonsmooth Domains, Theorem 2.4.2.7
(shifted Neumann problem; Fredholm on the mean-zero subspace). -/
structure GlobalNeumannBounds (n k : ℕ) (p : ℝ≥0∞) (C : ℝ) : Prop where
  hessian : ∀ (c : DomainPoint n) (R : ℝ), 0<R →
    ∀ (u : SobolevField n k) (H : DomainPoint n→HessMat n k), NeumannState c R p u H →
      normP c R p H ≤ C*normP c R p (fun x => tensorTrace (H x))
  gradient : ∀ (c : DomainPoint n) (R : ℝ), 0<R →
    ∀ (u : SobolevField n k) (H : DomainPoint n→HessMat n k), NeumannState c R p u H →
      ∀ x∈closedBall c R, ‖u.grad x‖≤C*R^(1-(n:ℝ)/p.toReal)*normP c R p (fun x => tensorTrace (H x))

/-- Absorption with an explicit factor 2 under the required coefficient
margin; the nonnegative Lᵖ norm X is the unknown. -/
lemma absorb_neumann {X Y C e D : ℝ} (hX : 0≤X) (hC : 0≤C)
    (_he : 0≤e) (hCe : C*e≤1/4)
    (h1 : X≤C*Y) (h2 : Y≤e*X+D) :
    X≤2*C*D := by
  have hh := h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  have hc := mul_le_mul_of_nonneg_right hCe hX
  have hD : 0≤C*D := by nlinarith
  nlinarith

/-- Small balls: the actual amplitude-one strong equation and the global
linear Neumann estimate suffice. -/
theorem normalized_small_ball {n k : ℕ} {p : ℝ≥0∞} {C : ℝ}
    (bounds : GlobalNeumannBounds n k p C) (hC : 0<C) (hp : 1≤p)
    (hα : 0≤1-(n:ℝ)/p.toReal)
    {V : ℝ} (_hV : 0≤V)
    (hunit : ∀ (c : DomainPoint n) (R : ℝ), R≤1 →
      MemLp (fun _ : DomainPoint n => (1:ℝ)) p (ballMeasure c R) ∧
      normP c R p (fun _ => (1:ℝ))≤V)
    (c : DomainPoint n) {R e : ℝ} (hR : 0<R) (hR1 : R≤1)
    (he : 0≤e) (he1 : e≤1) (hCe : C*e≤1/4)
    (u : SobolevField n k) (H : DomainPoint n→HessMat n k)
    (hu : NeumannState c R p u H)
    (hPDE : ∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖≤1+e*‖H x‖) :
    ∀ x∈closedBall c R, ‖u.grad x‖≤C*(2*C*V+V) := by
  have hMemH := hu.1.2.1
  have hMemT := memLp_tensorTrace_bootstrap hMemH
  obtain ⟨hMemo,hVo⟩ := hunit c R hR1
  have hh := (lpNorm_two_majorants (f := fun x => tensorTrace (H x)) (g := H)
    (i := fun _ => (1:ℝ)) (a:=e) (b:=1) hp he zero_le_one hMemT.aestronglyMeasurable hMemH hMemo
    (by filter_upwards [hPDE] with x hx; linarith)).2
  change normP c R p (fun x=>tensorTrace (H x)) ≤ e*normP c R p H + 1*normP c R p (fun _=>(1:ℝ)) at hh
  have hTrace : normP c R p (fun x=>tensorTrace (H x)) ≤ e*normP c R p H+V := by linarith
  have hH0 : 0≤normP c R p H := ENNReal.toReal_nonneg
  have hH := absorb_neumann hH0 hC.le he hCe (bounds.hessian c R hR u H hu) hTrace
  have ht : normP c R p (fun x=>tensorTrace (H x))≤2*C*V+V :=
    hTrace.trans (add_le_add ((mul_le_mul_of_nonneg_right he1 hH0).trans (by simpa using hH)) le_rfl)
  have hpow : R^(1-(n:ℝ)/p.toReal)≤1 := Real.rpow_le_one hR.le hR1 hα
  intro x hx
  have hg := bounds.gradient c R hR u H hu x hx
  exact hg.trans (by
    have hT0 : 0≤normP c R p (fun x=>tensorTrace (H x)) := ENNReal.toReal_nonneg
    calc
      _ ≤ C*1*normP c R p (fun x=>tensorTrace (H x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hT0
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left ht hC.le)

/-- Localized Hessian bound for a single chosen cutoff. The constant
is independent of the ball radius and point. Every step uses actual
Frobenius tensors, induced Sobolev product fields and finite Lᵖ norms. -/
theorem localized_hessian_bound {n k : ℕ} {p : ℝ≥0∞} {C CC V : ℝ}
    (bounds : GlobalNeumannBounds n k p C) (products : SobolevProductInputs n k p)
    (hC : 0<C) (hp : 1≤p) (hCC : 1≤CC) (_hV : 0≤V)
    (hlocal : ∀ (c x0 : DomainPoint n) (R : ℝ), MemLp (localIndicator x0) p (ballMeasure c R) ∧
      normP c R p (localIndicator x0)≤V)
    {c x0 : DomainPoint n} {R e S : ℝ} (hR : 0<R)
    (cut : LocalNeumannCutoff c x0 R CC)
    (he : 0≤e) (he1 : e≤1) (hCe : C*e≤1/4) (hS : 0≤S)
    (u : SobolevField n k) (H : DomainPoint n→HessMat n k)
    (hu : NeumannState c R p u H)
    (hSmall : ∀ x∈closedBall c R, ‖u.value x‖≤1)
    (hGrad : ∀ x∈closedBall c R, ‖u.grad x‖≤S)
    (hPDE : ∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖≤1+e*‖H x‖) :
    NeumannState c R p (cutoffField cut.χ u) (cutoffHess cut.χ u H) ∧
    normP c R p (cutoffHess cut.χ u H) ≤
      (2*C*(1+2*((n:ℝ)+1)*(((k*n*n:ℕ):ℝ)+1)*CC)*V)*(1+S) := by
  let w := cutoffField cut.χ u
  let K := cutoffHess cut.χ u H
  let D := 1+2*((n:ℝ)+1)*(((k*n*n:ℕ):ℝ)+1)*CC
  let E := D*(1+S)
  have hD : 0≤D := by dsimp [D]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hw := cutoff_neumannState products hR cut hu
  have hMemK := hw.1.2.1
  have hMemT := memLp_tensorTrace_bootstrap hMemK
  obtain ⟨hI,hVI⟩ := hlocal c x0 R
  have hB : ∀ᵐ x ∂ballMeasure c R,
      ‖tensorTrace (K x)‖≤e*‖K x‖+E*localIndicator x0 x := by
    have hBall : ∀ᵐ x ∂ballMeasure c R, x∈domainBall c R :=
      ae_restrict_mem isOpen_ball.measurableSet
    filter_upwards [hPDE,hBall] with x hx hx'
    have hxc : x∈closedBall c R := ball_subset_closedBall hx'
    have h := localized_trace_estimate cut hCC u H hxc he he1 hS (hSmall x hxc) (hGrad x hxc) hx
    by_cases hdist : dist x x0≤2
    · have hI : localIndicator x0 x=1 := by
        unfold localIndicator; rw [indicator_of_mem (by simpa [mem_closedBall] using hdist)]; rfl
      rw [hI,mul_one]
      simpa [K,E,D,hdist] using h
    · have hI : localIndicator x0 x=0 := by
        unfold localIndicator; rw [indicator_of_notMem (by simpa [mem_closedBall] using hdist)]
      rw [hI,mul_zero]
      simpa [K,hdist] using h
  have hh := (lpNorm_two_majorants (f := fun x=>tensorTrace (K x)) (g:=K) (i:=localIndicator x0)
    (a:=e) (b:=E) hp he hE hMemT.aestronglyMeasurable hMemK hI hB).2
  change normP c R p (fun x=>tensorTrace (K x))≤e*normP c R p K+E*normP c R p (localIndicator x0) at hh
  have hTrace : normP c R p (fun x=>tensorTrace (K x))≤e*normP c R p K+E*V :=
    hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hVI hE))
  have hK0 : 0≤normP c R p K := ENNReal.toReal_nonneg
  have hK := absorb_neumann hK0 hC.le he hCe (bounds.hessian c R hR w K hw) hTrace
  refine ⟨hw,hK.trans_eq ?_⟩
  dsimp only [E,D]
  ring

end
end DeGiorgiCartesian
