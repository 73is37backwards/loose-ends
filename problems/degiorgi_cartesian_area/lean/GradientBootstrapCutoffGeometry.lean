module

public import problems.degiorgi_cartesian_area.lean.SourceStatement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace DeGiorgiCartesian

open Set Metric
open scoped InnerProductSpace
noncomputable section

/-- A polynomial radial coordinate for a fixed-width collar. -/
def collarTau {n : ℕ} (c : DomainPoint n) (R : ℝ) (x : DomainPoint n) : ℝ :=
  (R^2-‖x-c‖^2)/(2*R)

/-- A polynomial warp whose normal derivative vanishes on the sphere. -/
def collarPsi {n : ℕ} (c : DomainPoint n) (R : ℝ) (x : DomainPoint n) : DomainPoint n :=
  c+(3/2-‖x-c‖^2/(2*R^2)) • (x-c)

lemma collarTau_smooth {n : ℕ} (c : DomainPoint n) (R : ℝ) :
    ContDiff ℝ ⊤ (collarTau c R) := by
  unfold collarTau
  have h : ContDiff ℝ ⊤ (fun x : DomainPoint n => ‖x-c‖^2) :=
    ((contDiff_id.sub contDiff_const : ContDiff ℝ ⊤ (fun x : DomainPoint n => x-c))).norm_sq ℝ
  exact (contDiff_const.sub h).div_const _

lemma collarPsi_smooth {n : ℕ} (c : DomainPoint n) (R : ℝ) :
    ContDiff ℝ ⊤ (collarPsi c R) := by
  unfold collarPsi
  have h1 : ContDiff ℝ ⊤ (fun x : DomainPoint n => x-c) := contDiff_id.sub contDiff_const
  have h2 := h1.norm_sq ℝ
  exact contDiff_const.add ((contDiff_const.sub (h2.div_const _)).smul h1)

lemma collarTau_interval {n : ℕ} {c x : DomainPoint n} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ closedBall c R) :
    0 ≤ collarTau c R x ∧ collarTau c R x ≤ R-‖x-c‖ := by
  have hr : ‖x-c‖≤R := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hnorm := norm_nonneg (x-c)
  unfold collarTau
  refine ⟨div_nonneg (by nlinarith) (by positivity),?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2*R)).2
  nlinarith [sq_nonneg (R-‖x-c‖)]

lemma collarTau_boundary {n : ℕ} {c x : DomainPoint n} {R : ℝ}
    (hx : dist x c=R) : collarTau c R x = 0 := by
  simp [collarTau,← dist_eq_norm,hx]

/-- On the ball, the warp moves a point by at most its collar coordinate. -/
lemma collarPsi_displacement {n : ℕ} {c x : DomainPoint n} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ closedBall c R) :
    ‖collarPsi c R x-x‖ ≤ collarTau c R x := by
  have hr : ‖x-c‖≤R := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hτ := (collarTau_interval hR hx).1
  have hEq : collarPsi c R x-x = (collarTau c R x / R) • (x-c) := by
    unfold collarPsi collarTau
    calc
      _ = (3/2-‖x-c‖^2/(2*R^2)-1) • (x-c) := by
        module
      _ = _ := by
        congr 1
        field_simp [hR.ne']
        ring
  rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hτ hR.le)]
  calc
    _ ≤ (collarTau c R x/R)*R := mul_le_mul_of_nonneg_left hr (div_nonneg hτ hR.le)
    _ = _ := div_mul_cancel₀ _ hR.ne'

lemma collarPsi_derivative_apply {n : ℕ} {c x v : DomainPoint n} {R : ℝ} (hR : 0 < R) :
    fderiv ℝ (collarPsi c R) x v =
      (3/2-‖x-c‖^2/(2*R^2)) • v -
        (⟪x-c,v⟫_ℝ/R^2) • (x-c) := by
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have h2 := h1.norm_sq
  have h3 := (hasFDerivAt_const (𝕜 := ℝ) (x := x) (3/2:ℝ)).sub (h2.mul_const (2*R^2)⁻¹)
  have h4 := (h3.smul h1).const_add c
  -- Extract the actual derivative from the chain/product rules.
  have hd : HasFDerivAt (collarPsi c R)
      ((3/2-‖x-c‖^2/(2*R^2)) • ContinuousLinearMap.id ℝ (DomainPoint n) -
        ((R^2)⁻¹ • innerSL ℝ (x-c)).smulRight (x-c)) x := by
    convert h4 using 1
    · ext y
      simp [collarPsi,div_eq_mul_inv]
    ext z
    simp [ContinuousLinearMap.smulRight_apply,
      div_eq_mul_inv]
    field_simp [hR.ne']
    module
  rw [hd.fderiv]
  simp [ContinuousLinearMap.smulRight_apply,div_eq_mul_inv,mul_comm,inner_sub_left]

/-- Exact, not approximate, vanishing of the outward normal derivative. -/
theorem collarPsi_normal_zero {n : ℕ} (c x : DomainPoint n) {R : ℝ}
    (hR : 0 < R) (hx : dist x c=R) :
    fderiv ℝ (collarPsi c R) x (x-c) = 0 := by
  rw [collarPsi_derivative_apply hR,real_inner_self_eq_norm_sq,← dist_eq_norm,hx]
  have h : R^2 / (2*R^2) = 1/2 := by field_simp [hR.ne']
  rw [h,div_self (pow_ne_zero _ hR.ne')]
  have he : (3/2:ℝ)-1/2=1 := by norm_num
  rw [he]
  simp

/-- The support of the polynomial collar cutoff is contained in a fixed
ball about the chosen point. The bound is 1/2+1/2+1/8=9/8. -/
theorem collar_support_bound {n : ℕ} {c x0 x : DomainPoint n} {R : ℝ}
    (hR : 1 ≤ R) (hx0 : x0 ∈ closedBall c R) (hx : x ∈ closedBall c R)
    (hnear : R-dist x0 c ≤ 1/8)
    (htau : |collarTau c R x| ≤ 1/2)
    (hwarp : ‖collarPsi c R x-collarPsi c R x0‖ ≤ 1/2) :
    ‖x-x0‖ ≤ 9/8 := by
  have hr : 0 < R := by linarith
  have hτ0 := (collarTau_interval hr hx0).2
  rw [← dist_eq_norm] at hτ0
  have hτx := (collarTau_interval hr hx).1
  have hmove := collarPsi_displacement hr hx
  have hmove0 := collarPsi_displacement hr hx0
  have ht := le_trans (le_abs_self _) htau
  have he : x-x0=(x-collarPsi c R x)+(collarPsi c R x-collarPsi c R x0)+
      (collarPsi c R x0-x0) := by abel
  rw [he]
  have hh := (norm_add_le ((x-collarPsi c R x)+(collarPsi c R x-collarPsi c R x0))
    (collarPsi c R x0-x0)).trans
    (add_le_add (norm_add_le (x-collarPsi c R x) (collarPsi c R x-collarPsi c R x0)) le_rfl)
  rw [norm_sub_rev x (collarPsi c R x)] at hh
  linarith

section Scaling
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Affine rescaling with matching input and output factors. -/
def scaledAround (f : E → Y) (c : E) (R : ℝ) (x : E) : Y :=
  R • f (R⁻¹ • (x-c))

lemma scale_input_derivative (c : E) (R : ℝ) (x : E) :
    HasFDerivAt (fun x : E => R⁻¹ • (x-c))
      (R⁻¹ • ContinuousLinearMap.id ℝ E) x := by
  convert ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul R⁻¹ using 1
  rfl

/-- The matching dilation cancels in the first derivative. -/
theorem scaledAround_fderiv (f : E → Y) (c : E) {R : ℝ} (hR : R ≠ 0)
    (hf : Differentiable ℝ f) (x : E) :
    fderiv ℝ (scaledAround f c R) x = fderiv ℝ f (R⁻¹ • (x-c)) := by
  have h := (hf _).hasFDerivAt.comp x (scale_input_derivative c R x)
  have hh := h.const_smul R
  change fderiv ℝ (R • (f ∘ fun x => R⁻¹ • (x-c))) x = _
  rw [hh.fderiv]
  ext v
  simp [smul_smul,hR]

/-- The second derivative retains exactly one inverse scale factor. -/
theorem scaledAround_fderiv₂ (f : E → Y) (c : E) {R : ℝ} (hR : R ≠ 0)
    (hf : ContDiff ℝ 2 f) (x : E) :
    fderiv ℝ (fderiv ℝ (scaledAround f c R)) x =
      R⁻¹ • fderiv ℝ (fderiv ℝ f) (R⁻¹ • (x-c)) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he : fderiv ℝ (scaledAround f c R) =
      fun x => fderiv ℝ f (R⁻¹ • (x-c)) := funext (scaledAround_fderiv f c hR hd)
  rw [he]
  have h := (hg _).hasFDerivAt.comp x (scale_input_derivative c R x)
  change fderiv ℝ (fderiv ℝ f ∘ fun x => R⁻¹ • (x-c)) x = _
  rw [h.fderiv]
  ext v w
  simp

end Scaling

/-- Exact scale relation for the collar polynomial. -/
lemma collarTau_scaled {n : ℕ} (c : DomainPoint n) {R : ℝ} (hR : 0 < R) :
    collarTau c R = scaledAround (collarTau (0 : DomainPoint n) 1) c R := by
  funext x
  unfold collarTau scaledAround
  simp only [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),smul_eq_mul]
  field_simp [hR.ne']

/-- Exact scale relation for the warp, up to a constant output translation. -/
lemma collarPsi_scaled {n : ℕ} (c : DomainPoint n) {R : ℝ} (hR : 0 < R) :
    collarPsi c R = fun x => c+scaledAround (collarPsi (0 : DomainPoint n) 1) c R x := by
  funext x
  unfold collarPsi scaledAround
  simp only [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),zero_add,smul_smul]
  congr 2
  field_simp [hR.ne']

/-- Any C² map has bounded first/second derivatives on the fixed compact unit
ball. The matching geometric scale then yields uniform bounds on every ball
of radius at least one, independent of center and radius. -/
theorem scaledAround_uniform_bounds {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : DomainPoint n → Y) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : DomainPoint n) (R : ℝ), 1 ≤ R →
      ∀ x ∈ closedBall c R,
        ‖fderiv ℝ (scaledAround f c R) x‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (scaledAround f c R)) x‖ ≤ C := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc1 : Continuous (fun x => ‖fderiv ℝ f x‖) := hf1.continuous.norm
  have hc2 : Continuous (fun x => ‖fderiv ℝ (fderiv ℝ f) x‖) :=
    (hf1.continuous_fderiv (by norm_num)).norm
  have hk : IsCompact (closedBall (0 : DomainPoint n) 1) := isCompact_closedBall _ _
  obtain ⟨C1,hC1⟩ := hk.bddAbove_image hc1.continuousOn
  obtain ⟨C2,hC2⟩ := hk.bddAbove_image hc2.continuousOn
  let C := max 1 (max C1 C2)
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro c R hR x hx
  have hr : 0 < R := by linarith
  have hnorm : ‖x-c‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hz : R⁻¹ • (x-c) ∈ closedBall (0:DomainPoint n) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),
      ← div_eq_inv_mul]
    exact (div_le_one hr).2 hnorm
  have h1 := hC1 (mem_image_of_mem _ hz)
  have h2 := hC2 (mem_image_of_mem _ hz)
  have hCpos : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have h2C : ‖fderiv ℝ (fderiv ℝ f) (R⁻¹ • (x-c))‖ ≤ C :=
    h2.trans ((le_max_right C1 C2).trans (le_max_right _ _))
  rw [scaledAround_fderiv f c hr.ne' (hf.differentiable (by norm_num)),
    scaledAround_fderiv₂ f c hr.ne' hf]
  refine ⟨h1.trans ((le_max_left C1 C2).trans (le_max_right _ _)),?_⟩
  calc
    ‖R⁻¹ • fderiv ℝ (fderiv ℝ f) (R⁻¹ • (x-c))‖ ≤ ‖R⁻¹‖ * ‖fderiv ℝ (fderiv ℝ f) (R⁻¹ • (x-c))‖  := ContinuousLinearMap.opNorm_smul_le _ _
    _ = R⁻¹ * ‖fderiv ℝ (fderiv ℝ f) (R⁻¹ • (x-c))‖ := by rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
    _ ≤ R⁻¹ * C := mul_le_mul_of_nonneg_left h2C (inv_nonneg.mpr hr.le)
    _ ≤ 1*C := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) hCpos
    _ = _ := one_mul _

end
end DeGiorgiCartesian
