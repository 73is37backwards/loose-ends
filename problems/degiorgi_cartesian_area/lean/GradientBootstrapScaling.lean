module

public import problems.degiorgi_cartesian_area.lean.GradientBootstrapProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

/-- Affine dilation taking a ball centered at zero to the original ball. -/
def affinePoint {n : ℕ} (c : DomainPoint n) (t : ℝ) (x : DomainPoint n) : DomainPoint n :=
  c + t • x

/-- Pullback of a first-order field by the affine dilation, and scalar rescaling. -/
def affineField {n k : ℕ} (c : DomainPoint n) (t a : ℝ) (u : SobolevField n k) :
    SobolevField n k where
  value x := a • u.value (affinePoint c t x)
  grad x := (a*t) • u.grad (affinePoint c t x)

/-- Pullback of the genuine Hessian under the same change of variables. -/
def affineHess {n k : ℕ} (c : DomainPoint n) (t a : ℝ) (H : DomainPoint n → HessMat n k)
    (x : DomainPoint n) : HessMat n k := (a*t^2) • H (affinePoint c t x)

/-- Ordinary affine Sobolev chain rule and Lebesgue change of variables. All fields
are generic pullbacks, not a nonlinear regularity or gradient-estimate premise. -/
structure GradientBootstrapScalingInputs (n k : ℕ) (p : ℝ≥0∞) : Prop where
  exponent : 2 ≤ p
  w1 : ∀ (c : DomainPoint n) (R t a : ℝ), 0 < R → 0 < t →
    ∀ u : SobolevField n k, W1 c R 2 u →
      W1 0 (R/t) 2 (affineField c t a u)
  w2 : ∀ (c : DomainPoint n) (R t a : ℝ), 0 < R → 0 < t →
    ∀ (u : SobolevField n k) (H : DomainPoint n → HessMat n k), W2 c R p u H →
      W2 0 (R/t) p (affineField c t a u) (affineHess c t a H)
  ae_pullback : ∀ (c : DomainPoint n) (R t : ℝ), 0 < R → 0 < t →
    ∀ P : DomainPoint n → Prop, (∀ᵐ x ∂ballMeasure c R, P x) ↔
      (∀ᵐ x ∂ballMeasure 0 (R/t), P (affinePoint c t x))
  memLp_pullback : ∀ (c : DomainPoint n) (R t : ℝ), 0 < R → 0 < t →
    ∀ (E : Type) [NormedAddCommGroup E], ∀ (q : ℝ≥0∞) (f : DomainPoint n → E),
      MemLp f q (ballMeasure c R) ↔ MemLp (fun x => f (affinePoint c t x)) q (ballMeasure 0 (R/t))
  normP_pullback : ∀ (c : DomainPoint n) (R t : ℝ), 0 < R → 0 < t →
    ∀ (E : Type) [NormedAddCommGroup E], ∀ (q : ℝ≥0∞) (f : DomainPoint n → E),
      q ≠ 0 → q ≠ ⊤ → MemLp f q (ballMeasure c R) →
      normP 0 (R/t) q (fun x => f (affinePoint c t x)) =
        (t⁻¹ : ℝ) ^ ((n:ℝ)/q.toReal) * normP c R q f

/-- Exact distance scaling, including at the boundary. -/
theorem affinePoint_dist {n : ℕ} (c : DomainPoint n) {t : ℝ} (ht : 0 < t) (x : DomainPoint n) :
    dist (affinePoint c t x) c = t * ‖x‖ := by
  rw [dist_eq_norm,affinePoint,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]

theorem affinePoint_closedBall {n : ℕ} (c : DomainPoint n) {R t : ℝ} (ht : 0 < t) (x : DomainPoint n) :
    x ∈ closedBall 0 (R/t) ↔ affinePoint c t x ∈ closedBall c R := by
  rw [mem_closedBall,mem_closedBall,dist_zero_right,affinePoint_dist c ht,le_div_iff₀ ht]
  rw [mul_comm]

theorem affinePoint_ball {n : ℕ} (c : DomainPoint n) {R t : ℝ} (ht : 0 < t) (x : DomainPoint n) :
    x ∈ domainBall 0 (R/t) ↔ affinePoint c t x ∈ domainBall c R := by
  rw [domainBall,domainBall,mem_ball,mem_ball,dist_zero_right,affinePoint_dist c ht,lt_div_iff₀ ht]
  rw [mul_comm]

/-- Every old closed-ball point has an explicit inverse image. -/
theorem affinePoint_closedBall_surj {n : ℕ} (c : DomainPoint n) {R t : ℝ} (ht : 0 < t)
    (y : DomainPoint n) (hy : y ∈ closedBall c R) :
    ∃ x ∈ closedBall 0 (R/t), affinePoint c t x = y := by
  let x := t⁻¹ • (y-c)
  have he : affinePoint c t x = y := by
    dsimp [affinePoint,x]
    rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    abel
  exact ⟨x,(affinePoint_closedBall c ht x).2 (by rwa [he]),he⟩

/-- Classical first derivative of the rescaled value field. -/
theorem derivativeMat_affineField {n k : ℕ} (c : DomainPoint n) (t a : ℝ)
    (u : SobolevField n k) (x : DomainPoint n)
    (hu : DifferentiableAt ℝ u.value (affinePoint c t x)) :
    derivativeMat (affineField c t a u).value x =
      (a*t) • derivativeMat u.value (affinePoint c t x) := by
  have hφ : HasFDerivAt (affinePoint c t) (t • ContinuousLinearMap.id ℝ (DomainPoint n)) x :=
    ((hasFDerivAt_id x).const_smul t).const_add c
  have hd := (hu.hasFDerivAt.comp x hφ).const_smul a
  have he : HasFDerivAt (affineField c t a u).value
      (a • (fderiv ℝ u.value (affinePoint c t x)).comp (t • ContinuousLinearMap.id ℝ (DomainPoint n))) x := hd
  ext ⟨i,j⟩
  rw [derivativeMat_apply,he.fderiv]
  simp [smul_smul,mul_assoc]

lemma matVec_smul_left_affine {n k : ℕ} (a : ℝ) (A : AreaMat n k) (v : DomainPoint n) :
    matVec (a • A) v = a • matVec A v := by
  ext i
  simp [matVec, Finset.mul_sum,mul_assoc]

lemma matVec_smul_right_affine {n k : ℕ} (a : ℝ) (A : AreaMat n k) (v : DomainPoint n) :
    matVec A (a • v) = a • matVec A v := by
  ext i
  simp [matVec, Finset.mul_sum,mul_left_comm]

/-- Affine change of variables preserves the actual homogeneous Neumann state,
including C¹ representative, continuous gradient, classical interior derivative,
and pointwise sphere-normal condition. -/
theorem affine_neumannState {n k : ℕ} {p : ℝ≥0∞} (I : GradientBootstrapScalingInputs n k p)
    (c : DomainPoint n) {R t : ℝ} (a : ℝ) (hR : 0 < R) (ht : 0 < t)
    (u : SobolevField n k) (H : DomainPoint n → HessMat n k) (hu : NeumannState c R p u H) :
    NeumannState 0 (R/t) p (affineField c t a u) (affineHess c t a H) := by
  rcases hu with ⟨hW2,hW1,hC,hGrad,hIdent,hN⟩
  have hm : MapsTo (affinePoint c t) (closedBall 0 (R/t)) (closedBall c R) :=
    fun x hx => (affinePoint_closedBall c ht x).mp hx
  have ha : ContDiff ℝ 1 (affinePoint c t) := by unfold affinePoint; fun_prop
  have hV : ContDiffOn ℝ 1 (affineField c t a u).value (closedBall 0 (R/t)) :=
    (hC.comp ha.contDiffOn hm).const_smul a
  have hG : ContinuousOn (affineField c t a u).grad (closedBall 0 (R/t)) :=
    (hGrad.comp ha.continuous.continuousOn hm).const_smul (a*t)
  refine ⟨I.w2 c R t a hR ht u H hW2,I.w1 c R t a hR ht u hW1,hV,hG,?_,?_⟩
  · intro x hx
    have hx' := (affinePoint_ball c ht x).mp hx
    have hn : closedBall c R ∈ 𝓝 (affinePoint c t x) :=
      mem_of_superset (isOpen_ball.mem_nhds hx') ball_subset_closedBall
    have hd := (hC.contDiffAt hn).differentiableAt (by norm_num)
    rw [derivativeMat_affineField c t a u x hd,← hIdent _ hx']
    rfl
  · intro x hx
    have hx' : dist (affinePoint c t x) c = R := by
      rw [affinePoint_dist c ht,← dist_zero_right, hx]
      field_simp
    have hz := hN _ hx'
    have he : affinePoint c t x-c = t • x := by simp [affinePoint]
    rw [he,matVec_smul_right_affine] at hz
    have hz' : matVec (u.grad (affinePoint c t x)) x = 0 := by
      rcases smul_eq_zero.mp hz with ht' | hz'
      · exact (ht.ne' ht').elim
      · exact hz'
    simp [affineField,matVec_smul_left_affine,hz']

/-- Normalization to amplitude one, with spatial scale √σ. -/
noncomputable def normalizedField {n k : ℕ} (c : DomainPoint n) (σ : ℝ) (u : SobolevField n k) :=
  affineField c (Real.sqrt σ) σ⁻¹ u
noncomputable def normalizedHess {n k : ℕ} (c : DomainPoint n) (σ : ℝ)
    (H : DomainPoint n → HessMat n k) := affineHess c (Real.sqrt σ) σ⁻¹ H

theorem normalizedHess_eq {n k : ℕ} (c : DomainPoint n) {σ : ℝ} (hσ : 0 < σ)
    (H : DomainPoint n → HessMat n k) (x : DomainPoint n) :
    normalizedHess c σ H x = H (affinePoint c (Real.sqrt σ) x) := by
  simp [normalizedHess,affineHess,Real.sq_sqrt hσ.le,inv_mul_cancel₀ hσ.ne']

theorem normalizedGrad_eq {n k : ℕ} (c : DomainPoint n) {σ : ℝ} (hσ : 0 < σ)
    (u : SobolevField n k) (x : DomainPoint n) :
    (normalizedField c σ u).grad x =
      (Real.sqrt σ)⁻¹ • u.grad (affinePoint c (Real.sqrt σ) x) := by
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have he : σ⁻¹ * Real.sqrt σ = (Real.sqrt σ)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt hσ.le]
  simp [normalizedField,affineField,he]

/-- Exact normalized state, amplitude bound, and AE elliptic inequality. -/
theorem normalized_state {n k : ℕ} {p : ℝ≥0∞} (I : GradientBootstrapScalingInputs n k p)
    (c : DomainPoint n) {R σ e : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (u : SobolevField n k) (H : DomainPoint n → HessMat n k)
    (hu : NeumannState c R p u H)
    (hSmall : ∀ x ∈ closedBall c R, ‖u.value x‖ ≤ σ)
    (hPDE : ∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖ ≤ 1+e*‖H x‖) :
    NeumannState 0 (R/Real.sqrt σ) p (normalizedField c σ u) (normalizedHess c σ H) ∧
    (∀ x ∈ closedBall 0 (R/Real.sqrt σ), ‖(normalizedField c σ u).value x‖ ≤ 1) ∧
    (∀ᵐ x ∂ballMeasure 0 (R/Real.sqrt σ), ‖tensorTrace (normalizedHess c σ H x)‖ ≤
      1+e*‖normalizedHess c σ H x‖) := by
  have hs := Real.sqrt_pos.2 hσ
  refine ⟨affine_neumannState I c σ⁻¹ hR hs u H hu,?_,?_⟩
  · intro x hx
    have hx' := (affinePoint_closedBall c hs x).mp hx
    change ‖σ⁻¹ • u.value (affinePoint c (Real.sqrt σ) x)‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ),← div_eq_inv_mul,div_le_iff₀ hσ]
    simpa using hSmall _ hx'
  · have h := (I.ae_pullback c R (Real.sqrt σ) hR hs _).mp hPDE
    filter_upwards [h] with x hx
    simpa only [normalizedHess_eq c hσ] using hx

/-- Scaling back the uniform gradient estimate produces exactly a √σ factor. -/
theorem normalized_gradient_imp {n k : ℕ} (c : DomainPoint n) {R σ K : ℝ} (hσ : 0 < σ)
    (u : SobolevField n k)
    (h : ∀ x ∈ closedBall 0 (R/Real.sqrt σ), ‖(normalizedField c σ u).grad x‖ ≤ K) :
    ∀ y ∈ closedBall c R, ‖u.grad y‖ ≤ K * Real.sqrt σ := by
  have hs := Real.sqrt_pos.2 hσ
  intro y hy
  obtain ⟨x,hx,he⟩ := affinePoint_closedBall_surj c hs y hy
  have h' := h x hx
  rw [normalizedGrad_eq c hσ,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),
    ← div_eq_inv_mul,div_le_iff₀ hs] at h'
  exact h'

end DeGiorgiCartesian
