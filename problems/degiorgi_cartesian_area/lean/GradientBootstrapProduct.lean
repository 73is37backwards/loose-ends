module

public import problems.degiorgi_cartesian_area.lean.GradientBootstrapCutoffs
public import problems.degiorgi_cartesian_area.lean.NeumannPicardInputs

@[expose] public section

namespace DeGiorgiCartesian

open Set Metric MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace BigOperators ContDiff
noncomputable section

/-- Scalar derivative on the jth coordinate basis vector. -/
def cutoffD {n : ℕ} (χ : DomainPoint n → ℝ) (x : DomainPoint n) (j : Fin n) : ℝ :=
  fderiv ℝ χ x (PiLp.single 2 j 1)

/-- Scalar mixed second derivative. -/
def cutoffDD {n : ℕ} (χ : DomainPoint n → ℝ) (x : DomainPoint n) (j l : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ χ) x (PiLp.single 2 l 1) (PiLp.single 2 j 1)

/-- Actual cutoff field and derivative, componentwise Leibniz rule. -/
def cutoffField {n k : ℕ} (χ : DomainPoint n → ℝ) (u : SobolevField n k) : SobolevField n k where
  value x := χ x • u.value x
  grad x := WithLp.toLp 2 (fun p => χ x * u.grad x p + u.value x p.1 * cutoffD χ x p.2)

/-- The three cross terms in the actual second derivative of χu. -/
def cutoffCross {n k : ℕ} (χ : DomainPoint n → ℝ) (u : SobolevField n k)
    (x : DomainPoint n) : HessMat n k :=
  WithLp.toLp 2 (fun p => cutoffD χ x p.2.1 * u.grad x (p.1,p.2.2) +
    cutoffD χ x p.2.2 * u.grad x (p.1,p.2.1) +
    cutoffDD χ x p.2.1 p.2.2 * u.value x p.1)

/-- The precise Hessian of the product field. -/
def cutoffHess {n k : ℕ} (χ : DomainPoint n → ℝ) (u : SobolevField n k)
    (H : DomainPoint n → HessMat n k) (x : DomainPoint n) : HessMat n k :=
  χ x • H x + cutoffCross χ u x

lemma abs_cutoffD_le {n : ℕ} {χ : DomainPoint n → ℝ} {x : DomainPoint n}
    (j : Fin n) {C : ℝ} (h : ‖fderiv ℝ χ x‖≤C) : |cutoffD χ x j|≤C := by
  have hh := (fderiv ℝ χ x).le_opNorm (PiLp.single 2 j (1:ℝ))
  simp only [PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs] at hh
  exact hh.trans h

lemma abs_cutoffDD_le {n : ℕ} {χ : DomainPoint n → ℝ} {x : DomainPoint n}
    (j l : Fin n) {C : ℝ} (h : ‖fderiv ℝ (fderiv ℝ χ) x‖≤C) : |cutoffDD χ x j l|≤C := by
  have hh := (fderiv ℝ (fderiv ℝ χ) x).le_opNorm₂ (PiLp.single 2 l (1:ℝ)) (PiLp.single 2 j (1:ℝ))
  simp only [PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs] at hh
  exact hh.trans h

/-- A coarse finite-dimensional Frobenius estimate adequate for the cutoff.
Using card+1 avoids any nonempty-index edge case. -/
lemma euclidean_norm_le_card {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) {D : ℝ}
    (hD : 0≤D) (hv : ∀ i, |v i|≤D) :
    ‖v‖ ≤ ((Fintype.card ι : ℝ)+1)*D := by
  have hh : ‖v‖^2 ≤ (Fintype.card ι : ℝ)*D^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : ι, D^2 := sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = _ := by simp
  have hc : 0≤(Fintype.card ι : ℝ) := by positivity
  have hsq : (Fintype.card ι : ℝ)*D^2 ≤ (((Fintype.card ι : ℝ)+1)*D)^2 := by
    nlinarith [mul_nonneg (sq_nonneg D) (show 0≤(Fintype.card ι : ℝ)^2+(Fintype.card ι : ℝ)+1 by positivity)]
  nlinarith [hh.trans hsq, norm_nonneg v, show 0≤((Fintype.card ι : ℝ)+1)*D by positivity]

lemma cutoffCross_bound {n k : ℕ} {χ : DomainPoint n→ℝ} {u : SobolevField n k}
    {x : DomainPoint n} {C S : ℝ} (hC : 0≤C) (hS : 0≤S)
    (hu : ‖u.value x‖≤1) (hA : ‖u.grad x‖≤S)
    (hχ : ‖fderiv ℝ χ x‖≤C) (hχ2 : ‖fderiv ℝ (fderiv ℝ χ) x‖≤C) :
    ‖cutoffCross χ u x‖ ≤ ((((k*n*n : ℕ):ℝ)+1)*C)*(2*S+1) := by
  have he : ‖cutoffCross χ u x‖ ≤ ((Fintype.card (Fin k × Fin n × Fin n) : ℝ)+1)*(C*(2*S+1)) := by
    apply euclidean_norm_le_card _ (by positivity)
    rintro ⟨i,j,l⟩
    change |cutoffD χ x j * u.grad x (i,l) + cutoffD χ x l * u.grad x (i,j) +
      cutoffDD χ x j l * u.value x i| ≤ C*(2*S+1)
    have h1 : |u.grad x (i,l)|≤S :=
      ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u.grad x) (i,l)) :
        |u.grad x (i,l)|≤‖u.grad x‖).trans hA
    have h2 : |u.grad x (i,j)|≤S :=
      ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u.grad x) (i,j)) :
        |u.grad x (i,j)|≤‖u.grad x‖).trans hA
    have h3 : |u.value x i|≤1 :=
      ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u.value x) i) :
        |u.value x i|≤‖u.value x‖).trans hu
    calc
      _ ≤ |cutoffD χ x j * u.grad x (i,l)| + |cutoffD χ x l * u.grad x (i,j)| +
          |cutoffDD χ x j l * u.value x i| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C*S+C*S+C*1 := by
        simp only [abs_mul]
        exact add_le_add (add_le_add
          (mul_le_mul (abs_cutoffD_le j hχ) h1 (abs_nonneg _) hC)
          (mul_le_mul (abs_cutoffD_le l hχ) h2 (abs_nonneg _) hC))
          (mul_le_mul (abs_cutoffDD_le j l hχ2) h3 (abs_nonneg _) hC)
      _ = _ := by ring
  simpa [Fintype.card_prod,Fintype.card_fin,mul_assoc,Nat.cast_mul] using he

/-- Elementary actual tensor-trace norm bound. -/
lemma tensorTrace_norm_le {n k : ℕ} (H : HessMat n k) :
    ‖tensorTrace H‖ ≤ (n:ℝ)*‖H‖ := by
  unfold tensorTrace
  calc
    _ ≤ ∑ j : Fin n, ‖matColumn (hessSlice H j) j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖H‖ :=
      sum_le_sum fun j _ => (norm_matColumn_le _ _).trans (norm_hessSlice_le _ _)
    _ = _ := by simp

lemma tensorTrace_add {n k : ℕ} (H K : HessMat n k) :
    tensorTrace (H+K) = tensorTrace H+tensorTrace K := by
  ext i
  simp [tensorTrace_apply,sum_add_distrib]

lemma tensorTrace_smul {n k : ℕ} (r : ℝ) (H : HessMat n k) :
    tensorTrace (r • H) = r • tensorTrace H := by
  ext i
  simp [tensorTrace_apply,mul_sum]

/-- Pointwise localization bound: no elliptic estimate for localized systems
is assumed. The only differential identity here is the explicit product
Hessian, and the original source inequality is the AE strong equation bound. -/
theorem localized_trace_estimate {n k : ℕ} {c x0 : DomainPoint n} {R C : ℝ}
    (cut : LocalNeumannCutoff c x0 R C) (hC : 1≤C)
    (u : SobolevField n k) (H : DomainPoint n→HessMat n k)
    {x : DomainPoint n} (hx : x∈closedBall c R) {e S : ℝ} (he : 0≤e) (he1 : e≤1) (hS : 0≤S)
    (hu : ‖u.value x‖≤1) (hA : ‖u.grad x‖≤S)
    (hpde : ‖tensorTrace (H x)‖≤1+e*‖H x‖) :
    ‖tensorTrace (cutoffHess cut.χ u H x)‖ ≤
      e*‖cutoffHess cut.χ u H x‖ +
      if dist x x0≤2 then (1+2*((n:ℝ)+1)*(((k*n*n:ℕ):ℝ)+1)*C)*(1+S) else 0 := by
  let T := cutoffCross cut.χ u x
  let W := cutoffHess cut.χ u H x
  have hrange := cut.range x
  have hT : ‖T‖≤((((k*n*n:ℕ):ℝ)+1)*C)*(2*S+1) :=
    cutoffCross_bound (by linarith) hS hu hA (cut.derivBound x hx).1 (cut.derivBound x hx).2
  have hrev : cut.χ x * ‖H x‖≤ ‖W‖+‖T‖ := by
    have hEq : cut.χ x • H x = W-T := by dsimp [W,cutoffHess,T]; abel
    calc
      _ = ‖cut.χ x • H x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hrange.1]
      _ = ‖W-T‖ := congrArg _ hEq
      _ ≤ _ := norm_sub_le _ _
  have htrace : ‖tensorTrace W‖ ≤ cut.χ x*‖tensorTrace (H x)‖+(n:ℝ)*‖T‖ := by
    change ‖tensorTrace (cut.χ x • H x+T)‖ ≤ _
    rw [tensorTrace_add,tensorTrace_smul]
    calc
      _ ≤ ‖cut.χ x • tensorTrace (H x)‖+‖tensorTrace T‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hrange.1]; exact add_le_add le_rfl (tensorTrace_norm_le T)
  by_cases hs : dist x x0≤2
  · rw [ite_eq_left hs]
    change ‖tensorTrace W‖ ≤ e*‖W‖+_
    have h1 := mul_le_mul_of_nonneg_left hpde hrange.1
    have h2 := mul_le_mul_of_nonneg_left hrev he
    have h3 := mul_le_mul_of_nonneg_left hT (show 0≤(n:ℝ)+e by positivity)
    have hfac : 0 ≤ (((k*n*n:ℕ):ℝ)+1)*C := by positivity
    have h4 : ((n:ℝ)+e)*((((k*n*n:ℕ):ℝ)+1)*C)*(2*S+1) ≤
        ((n:ℝ)+1)*((((k*n*n:ℕ):ℝ)+1)*C)*(2*(1+S)) := by
      gcongr; linarith
    have h5 : 1≤1+S := by linarith
    nlinarith [htrace,h1,h2,h3,h4,h5,hrange.2]
  · rw [ite_eq_right hs]
    obtain ⟨h0,h1,h2⟩ := cut.localZero x hx (lt_of_not_ge hs)
    have hZ : W=0 := by
      ext ⟨i,j,l⟩
      simp [W,cutoffHess,cutoffCross,cutoffD,cutoffDD,h0,h1,h2]
    change ‖tensorTrace W‖ ≤ e*‖W‖+0
    rw [hZ]
    have ht : tensorTrace (0 : HessMat n k)=0 := by ext i; simp [tensorTrace_apply]
    simp [ht]

/-- Coordinate expansion of a Euclidean vector into the actual coordinate
basis used by the derivative matrix. -/
lemma sum_coordinate_basis {n : ℕ} (v : DomainPoint n) :
    (∑ j : Fin n, v j • PiLp.single 2 j (1:ℝ)) = v := by
  ext i
  change (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
    (∑ j : Fin n, v j • PiLp.single 2 j (1:ℝ)) = _
  rw [map_sum]
  simp [PiLp.single_apply]

lemma cutoffD_dot {n : ℕ} (χ : DomainPoint n→ℝ) (x v : DomainPoint n) :
    (∑ j : Fin n, cutoffD χ x j * v j) = fderiv ℝ χ x v := by
  calc
    _ = fderiv ℝ χ x (∑ j : Fin n, v j • PiLp.single 2 j (1:ℝ)) := by
      rw [map_sum]
      apply sum_congr rfl
      intro j hj
      rw [map_smul]
      simp [cutoffD,mul_comm]
    _ = _ := congrArg (fderiv ℝ χ x) (sum_coordinate_basis v)

/-- Pointwise Neumann trace of the product with the actual cutoff. -/
theorem cutoff_normalZero {n k : ℕ} {c x0 : DomainPoint n} {R C : ℝ}
    (cut : LocalNeumannCutoff c x0 R C) (u : SobolevField n k) (hu : normalZero c R u.grad) :
    normalZero c R (cutoffField cut.χ u).grad := by
  intro x hx
  have hn := cut.normal x hx
  have hU := hu x hx
  ext i
  have hi := congrArg (fun v : TargetPoint k => v i) hU
  change (∑ j, u.grad x (i,j)*(x-c) j) = 0 at hi
  change (∑ j, (cut.χ x*u.grad x (i,j)+u.value x i*cutoffD cut.χ x j)*(x-c) j)=0
  simp_rw [add_mul,mul_assoc]
  rw [sum_add_distrib,← mul_sum,hi,mul_zero,zero_add,← mul_sum,cutoffD_dot,hn,mul_zero]

/-- The product's actual gradient agrees with the original on the selected
center because the cutoff is locally constant one there. -/
theorem cutoff_gradient_center {n k : ℕ} {c x0 : DomainPoint n} {R C : ℝ}
    (cut : LocalNeumannCutoff c x0 R C) (u : SobolevField n k) :
    (cutoffField cut.χ u).grad x0 = u.grad x0 := by
  have hχ := cut.oneNear.eq_of_nhds
  have hD : fderiv ℝ cut.χ x0=0 := by simpa using cut.oneNear.fderiv_eq (𝕜:=ℝ)
  ext ⟨i,j⟩
  simp [cutoffField,cutoffD,hχ,hD]

/-- The product's value and continuous-gradient representatives remain
C¹/continuous on the closed ball by ordinary calculus. -/
theorem cutoff_representatives {n k : ℕ} {c x0 : DomainPoint n} {R C : ℝ}
    (cut : LocalNeumannCutoff c x0 R C) (u : SobolevField n k)
    (hv : ContDiffOn ℝ 1 u.value (closedBall c R)) (hgrad : ContinuousOn u.grad (closedBall c R)) :
    ContDiffOn ℝ 1 (cutoffField cut.χ u).value (closedBall c R) ∧
    ContinuousOn (cutoffField cut.χ u).grad (closedBall c R) := by
  refine ⟨(cut.smooth.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).contDiffOn.smul hv,?_⟩
  have hdc : Continuous (fderiv ℝ cut.χ) := cut.smooth.continuous_fderiv (by simp)
  have hc : ContinuousOn (fun x => WithLp.toLp 2 (fun p : Fin k × Fin n =>
        cut.χ x * u.grad x p + u.value x p.1 * cutoffD cut.χ x p.2)) (closedBall c R) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin k × Fin n => ℝ)).comp_continuousOn
    apply continuousOn_pi.2
    intro p
    have hcd : Continuous (fun x => cutoffD cut.χ x p.2) := by
      unfold cutoffD
      exact hdc.clm_apply continuous_const
    exact (cut.smooth.continuous.continuousOn.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin k × Fin n => ℝ) p).comp_continuousOn hgrad)).add
      (((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) p.1).comp_continuousOn hv.continuousOn).mul hcd.continuousOn)
  exact hc

/-- Actual derivative equality at interior points of the weak product. -/
theorem cutoff_derivative_inside {n k : ℕ} {c x0 : DomainPoint n} {R C : ℝ}
    (cut : LocalNeumannCutoff c x0 R C) (u : SobolevField n k)
    (hv : ContDiffOn ℝ 1 u.value (closedBall c R))
    (hgrad : ∀ x∈domainBall c R, u.grad x=derivativeMat u.value x) :
    ∀ x∈domainBall c R, (cutoffField cut.χ u).grad x =
      derivativeMat (cutoffField cut.χ u).value x := by
  intro x hx
  have hb : x∈ball c R := hx
  have hd : DifferentiableAt ℝ u.value x :=
    (hv.contDiffAt (closedBall_mem_nhds_of_mem hb)).differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ cut.χ x := cut.smooth.differentiable (by simp) x
  ext ⟨i,j⟩
  change cut.χ x*u.grad x (i,j)+u.value x i*cutoffD cut.χ x j =
    (fderiv ℝ (fun y => cut.χ y • u.value y) x (PiLp.single 2 j 1)) i
  rw [hgrad x hx,fderiv_fun_smul hc hd]
  simp [cutoffD,mul_comm]

/-- Ordinary weak Sobolev product rules for smooth scalar multiplication.
For the actual representatives above, the Hessian is precisely the
componentwise product formula (Adams--Fournier, Sobolev Spaces, Ch. 3).
This input does not impose any PDE, bound, or uniform cutoff conclusion. -/
structure SobolevProductInputs (n k : ℕ) (p : ℝ≥0∞) : Prop where
  productW2 : ∀ (c : DomainPoint n) (R : ℝ) (u : SobolevField n k)
    (H : DomainPoint n→HessMat n k) (χ : DomainPoint n→ℝ),
    0<R → W2 c R p u H → ContDiff ℝ (∞:ℕ∞ω) χ →
      W2 c R p (cutoffField χ u) (cutoffHess χ u H)
  productW1 : ∀ (c : DomainPoint n) (R : ℝ) (u : SobolevField n k)
    (χ : DomainPoint n→ℝ), 0<R → W1 c R 2 u → ContDiff ℝ (∞:ℕ∞ω) χ →
      W1 c R 2 (cutoffField χ u)

/-- The cutoff product has actual homogeneous Neumann state; the only
external step is the ordinary weak Sobolev product rule. -/
theorem cutoff_neumannState {n k : ℕ} {c x0 : DomainPoint n} {R C : ℝ} {p : ℝ≥0∞}
    (products : SobolevProductInputs n k p) (hR : 0<R)
    (cut : LocalNeumannCutoff c x0 R C) {u : SobolevField n k}
    {H : DomainPoint n→HessMat n k} (hu : NeumannState c R p u H) :
    NeumannState c R p (cutoffField cut.χ u) (cutoffHess cut.χ u H) := by
  obtain ⟨hW2,hW1,hv,hgrad,hi,hn⟩ := hu
  obtain ⟨hcv,hcg⟩ := cutoff_representatives cut u hv hgrad
  exact ⟨products.productW2 c R u H cut.χ hR hW2 cut.smooth,
    products.productW1 c R u cut.χ hR hW1 cut.smooth,
    hcv,hcg,cutoff_derivative_inside cut u hv hi,cutoff_normalZero cut u hn⟩

end
end DeGiorgiCartesian
