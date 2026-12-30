module

public import problems.degiorgi_cartesian_area.lean.VariationalFidelity
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-- Exact derivative of the regularized fidelity along a real variation. -/
theorem smoothFidelity_hasDerivAt {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (a b v : TargetPoint k) (t : ℝ) :
    HasDerivAt (fun s : ℝ => smoothFidelity ε (a+s•v) b)
      ⟪fidelityGradient ε (a+t•v) b,v⟫_ℝ t := by
  have ha : HasDerivAt (fun s : ℝ => a+s•v-b) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add a).sub_const b
  have hsq := ha.norm_sq.const_add (ε^2)
  have hpos : ε^2 + ‖a+t•v-b‖^2 ≠ 0 := by positivity
  have hd := hsq.sqrt hpos
  convert hd using 1 <;> try rfl
  unfold fidelityGradient
  rw [real_inner_smul_left]
  change (smoothFidelity ε (a+t•v) b)⁻¹ * ⟪a+t•v-b,v⟫_ℝ =
    2 * ⟪a+t•v-b,v⟫_ℝ / (2*smoothFidelity ε (a+t•v) b)
  field_simp [(smoothFidelity_pos hε (a+t•v) b).ne']

/-- The arithmetic upper tangent bound on the smoothed fidelity. It holds
for both positive and negative variations, without differentiating an integral. -/
theorem smoothFidelity_taylor_upper {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (a b v : TargetPoint k) (t : ℝ) :
    smoothFidelity ε (a+t•v) b ≤ smoothFidelity ε a b +
      t * ⟪fidelityGradient ε a b,v⟫_ℝ + (1/(2*ε))*t^2*‖v‖^2 := by
  let A := smoothFidelity ε a b
  let B := smoothFidelity ε (a+t•v) b
  have hA : 0 < A := smoothFidelity_pos hε a b
  have hB : 0 ≤ B := smoothFidelity_nonneg _ _ _
  have hA2 : A^2 = ε^2+‖a-b‖^2 := Real.sq_sqrt (by positivity)
  have hB2 : B^2 = ε^2+‖(a-b)+t•v‖^2 := by
    rw [show (a-b)+t•v = a+t•v-b by abel]
    exact Real.sq_sqrt (by positivity)
  have hεA : ε ≤ A := by nlinarith [sq_nonneg ‖a-b‖]
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hB2
  have hq : B ≤ A + (2*t*⟪a-b,v⟫_ℝ+t^2*‖v‖^2)/(2*A) := by
    have hm : 0 < 2*A := by positivity
    apply le_of_mul_le_mul_right _ hm
    rw [add_mul,div_mul_cancel₀ _ hm.ne']
    nlinarith [sq_nonneg (B-A),hA2,hB2]
  change B ≤ A+t*⟪A⁻¹•(a-b),v⟫_ℝ+(1/(2*ε))*t^2*‖v‖^2
  rw [real_inner_smul_left]
  calc
    B ≤ A + (2*t*⟪a-b,v⟫_ℝ+t^2*‖v‖^2)/(2*A) := hq
    _ = A+t*(A⁻¹*⟪a-b,v⟫_ℝ)+(1/(2*A))*t^2*‖v‖^2 := by field_simp [hA.ne']; ring
    _ ≤ _ := by
      have hh : 1/(2*A) ≤ 1/(2*ε) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      gcongr

/-- A uniformly Lipschitz gradient yields a global quadratic Taylor bound.
The constant L (rather than L/2) is sufficient for the first variation. -/
theorem density_taylor_abs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {D : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ A, HasFDerivAt F (innerSL ℝ (D A)) A)
    (hLip : ∀ A B, ‖D A-D B‖ ≤ L*‖A-B‖) (A X : E) :
    |F (A+X)-F A-⟪D A,X⟫_ℝ| ≤ L*‖X‖^2 := by
  let f := fun t : ℝ => F (A+t•X)-F A-t*⟪D A,X⟫_ℝ
  let f' := fun t : ℝ => ⟪D (A+t•X)-D A,X⟫_ℝ
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have hh := (hD (A+t•X)).comp_hasDerivAt t (((hasDerivAt_id t).smul_const X).const_add A)
    have h := (hh.sub_const (F A)).sub ((hasDerivAt_id t).mul_const ⟪D A,X⟫_ℝ)
    convert h using 1
    · rfl
    · simp [f',inner_sub_left]
  have hb (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖f' t‖ ≤ L*‖X‖^2 := by
    have h1 := hLip (A+t•X) A
    rw [add_sub_cancel_left, norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h1
    calc
      ‖f' t‖ = |⟪D (A+t•X)-D A,X⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖D (A+t•X)-D A‖*‖X‖ := abs_real_inner_le_norm _ _
      _ ≤ (L*(t*‖X‖))*‖X‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg X)
      _ ≤ L*‖X‖^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (mul_nonneg hL (sq_nonneg ‖X‖))]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simpa [f,Real.norm_eq_abs] using hh

theorem density_taylor_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {D : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ A, HasFDerivAt F (innerSL ℝ (D A)) A)
    (hLip : ∀ A B, ‖D A-D B‖ ≤ L*‖A-B‖) (A X : E) (t : ℝ) :
    F (A+t•X) ≤ F A+t*⟪D A,X⟫_ℝ+L*t^2*‖X‖^2 := by
  have h := (abs_le.mp (density_taylor_abs hL hD hLip A (t•X))).2
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  linarith


/-- Scalar multiplication preserves the literal weak-gradient relation. -/
def SobolevField.scale {n k : ℕ} (u : SobolevField n k) (t : ℝ) :
    SobolevField n k := ⟨t • u.value,t • u.grad⟩

theorem W1.scale {n k : ℕ} {c : DomainPoint n} {R : ℝ} {p : ℝ≥0∞}
    {u : SobolevField n k} (hu : W1 c R p u) (t : ℝ) : W1 c R p (u.scale t) := by
  refine ⟨hu.1.const_smul t,hu.2.1.const_smul t,?_⟩
  intro i j φ hφ
  change (∫ x, ((t•u.value x) i) * fderiv ℝ φ x (PiLp.single 2 j 1) ∂ballMeasure c R) =
    -(∫ x, ((t•u.grad x) (i,j)) * φ x ∂ballMeasure c R)
  simp only [PiLp.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [hu.2.2 i j φ hφ]
  ring

def SobolevField.variation {n k : ℕ} (u v : SobolevField n k) (t : ℝ) :
    SobolevField n k := u.sub (v.scale (-t))

@[simp] theorem SobolevField.variation_value {n k : ℕ} (u v : SobolevField n k) (t : ℝ)
    (x : DomainPoint n) : (u.variation v t).value x = u.value x+t•v.value x := by
  simp [SobolevField.variation,SobolevField.scale,sub_eq_add_neg,neg_smul]

@[simp] theorem SobolevField.variation_grad {n k : ℕ} (u v : SobolevField n k) (t : ℝ)
    (x : DomainPoint n) : (u.variation v t).grad x = u.grad x+t•v.grad x := by
  simp [SobolevField.variation,SobolevField.scale,sub_eq_add_neg,neg_smul]

theorem W1.variation {n k : ℕ} {c : DomainPoint n} {R : ℝ} {p : ℝ≥0∞}
    {u v : SobolevField n k} (hp : 1 ≤ p) (hu : W1 c R p u) (hv : W1 c R p v)
    (t : ℝ) : W1 c R p (u.variation v t) :=
  hu.sub hp (hv.scale (-t))

theorem continuous_smoothFidelity_pair {k : ℕ} (ε : ℝ) :
    Continuous (fun p : TargetPoint k × TargetPoint k => smoothFidelity ε p.1 p.2) := by
  unfold smoothFidelity
  fun_prop

theorem continuous_fidelityGradient_pair {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : TargetPoint k × TargetPoint k => fidelityGradient ε p.1 p.2) := by
  unfold fidelityGradient
  exact ((continuous_smoothFidelity_pair ε).inv₀ (fun p =>
    (smoothFidelity_pos hε p.1 p.2).ne')).smul (continuous_fst.sub continuous_snd)

theorem fidelityGradient_memLp {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    {ε : ℝ} (hε : 0 < ε) {u g : DomainPoint n → TargetPoint k}
    (hu : AEStronglyMeasurable u (ballMeasure c R))
    (hg : AEStronglyMeasurable g (ballMeasure c R)) :
    MemLp (fun x => fidelityGradient ε (u x) (g x)) 2 (ballMeasure c R) := by
  have hm := (continuous_fidelityGradient_pair hε).comp_aestronglyMeasurable (hu.prodMk hg)
  exact MemLp.of_bound hm 1 (Filter.Eventually.of_forall fun x => fidelityGradient_norm_le hε _ _)

theorem smoothFidelity_integrable {n k : ℕ} {c : DomainPoint n} {R : ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {u g : DomainPoint n → TargetPoint k}
    (hu : Integrable u (ballMeasure c R)) (hg : Integrable g (ballMeasure c R)) :
    Integrable (fun x => smoothFidelity ε (u x) (g x)) (ballMeasure c R) := by
  have hm := (continuous_smoothFidelity_pair ε).comp_aestronglyMeasurable (hu.1.prodMk hg.1)
  apply ((hu.sub hg).norm.add (integrable_const ε)).mono' hm
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (smoothFidelity_nonneg _ _ _)]
    exact smoothFidelity_le_norm_add hε _ _

section IntegralBounds

variable {n : ℕ} {c : DomainPoint n} {R : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every L² inner product is integrable; here proved directly by Young's
inequality, so no Hilbert-space representation of W¹,² is needed. -/
theorem integrable_inner_L2 {u v : DomainPoint n → E}
    (hu : MemLp u 2 (ballMeasure c R)) (hv : MemLp v 2 (ballMeasure c R)) :
    Integrable (fun x => ⟪u x,v x⟫_ℝ) (ballMeasure c R) := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  apply ((hu2.add hv2).const_mul (1/2:ℝ)).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    change |⟪u x,v x⟫_ℝ| ≤ (1/2:ℝ)*(‖u x‖^2+‖v x‖^2)
    have h := abs_real_inner_le_norm (u x) (v x)
    nlinarith [sq_nonneg (‖u x‖-‖v x‖)]

omit [InnerProductSpace ℝ E] in theorem density_gradient_memLp {D : E → E} {L : ℝ}
    (hDc : Continuous D) (hLip : ∀ A B, ‖D A-D B‖ ≤ L*‖A-B‖)
    {u : DomainPoint n → E} (hu : MemLp u 2 (ballMeasure c R)) :
    MemLp (fun x => D (u x)) 2 (ballMeasure c R) := by
  have hb : MemLp (fun x => ‖D 0‖+L*‖u x‖) 2 (ballMeasure c R) :=
    (memLp_const ‖D 0‖).add (hu.norm.const_smul L)
  apply hb.mono' (hDc.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    have hh := hLip (u x) 0
    rw [sub_zero] at hh
    linarith [norm_sub_norm_le (D (u x)) (D 0)]

/-- Quadratic growth of the density derived from the differentiable Lipschitz
gradient. The L² gradient field consequently has finite real energy. -/
theorem density_integrable {F : E → ℝ} {D : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ A, 0 ≤ F A)
    (hD : ∀ A, HasFDerivAt F (innerSL ℝ (D A)) A)
    (hLip : ∀ A B, ‖D A-D B‖ ≤ L*‖A-B‖) {u : DomainPoint n → E}
    (hu : MemLp u 2 (ballMeasure c R)) :
    Integrable (fun x => F (u x)) (ballMeasure c R) := by
  have hFcont : Continuous F := continuous_iff_continuousAt.2 fun A => (hD A).continuousAt
  have hu1 := (hu.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).norm
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  apply (((integrable_const (F 0)).add (hu1.const_mul ‖D 0‖)).add (hu2.const_mul L)).mono'
    (hFcont.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hF _)]
    change F (u x) ≤ F 0+‖D 0‖*‖u x‖+L*‖u x‖^2
    have h := density_taylor_upper hL hD hLip 0 (u x) 1
    simp only [one_smul,zero_add,one_mul,one_pow,mul_one] at h
    linarith [real_inner_le_norm (D 0) (u x)]

end IntegralBounds

/-- Literal lintegral cost agrees with a finite nonnegative real integral on
the actual Sobolev class. -/
theorem regularizedCost_real {n k : ℕ} {c : DomainPoint n} {R ε L : ℝ}
    (hε : 0 ≤ ε) (hL : 0 ≤ L)
    {F : AreaMat n k → ℝ} {D : AreaMat n k → AreaMat n k}
    (hF : ∀ A, 0 ≤ F A) (hD : ∀ A, HasFDerivAt F (innerSL ℝ (D A)) A)
    (hLip : ∀ A B, ‖D A-D B‖ ≤ L*‖A-B‖)
    {g : DomainPoint n → TargetPoint k} (hg : Integrable g (ballMeasure c R))
    (u : SobolevField n k) (hu : W1 c R 2 u) :
    regularizedCost c R ε F g u =
      ENNReal.ofReal (∫ x, F (u.grad x)+smoothFidelity ε (u.value x) (g x) ∂ballMeasure c R) := by
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (density_integrable hL hF hD hLip hu.2.1).add
      (smoothFidelity_integrable hε (hu.1.integrable (by norm_num)) hg)
  · exact Filter.Eventually.of_forall fun x => add_nonneg (hF _) (smoothFidelity_nonneg _ _ _)

theorem linear_term_zero_of_all_variations {A C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t*A+t^2*C) : A=0 := by
  by_contra hn
  let t := -A/(2*(C+1))
  have ht := h t
  have hp : 0 < C+1 := by linarith
  have he : t*A+t^2*C = -(A^2*(C+2)/(4*(C+1)^2)) := by
    dsimp [t]
    field_simp [hp.ne']
    ring
  rw [he] at ht
  have hpositive : 0 < A^2*(C+2)/(4*(C+1)^2) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hn) (by linarith)) (by positivity)
  linarith


/-- The unconstrained regularized minimum satisfies the actual weak Euler
equation. Both signs of every W¹,² variation are valid. The integrated
quadratic Taylor upper bound proves first variation without an external
differentiation-under-integral premise. -/
theorem weakEuler_of_global_min {n k : ℕ} {c : DomainPoint n} {R ε L : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L)
    {F : AreaMat n k → ℝ} {D : AreaMat n k → AreaMat n k}
    (hF : ∀ A, 0 ≤ F A) (hDc : Continuous D)
    (hD : ∀ A, HasFDerivAt F (innerSL ℝ (D A)) A)
    (hLip : ∀ A B, ‖D A-D B‖ ≤ L*‖A-B‖)
    {g : DomainPoint n → TargetPoint k} (hg : Integrable g (ballMeasure c R))
    (u : SobolevField n k) (hu : W1 c R 2 u)
    (hmin : ∀ w : SobolevField n k, W1 c R 2 w →
      regularizedCost c R ε F g u ≤ regularizedCost c R ε F g w) :
    WeakEuler c R D u (fun x => fidelityGradient ε (u.value x) (g x)) := by
  intro φ hφ
  let μ := ballMeasure c R
  let h := fun x => fidelityGradient ε (u.value x) (g x)
  let E := fun w : SobolevField n k => fun x => F (w.grad x)+smoothFidelity ε (w.value x) (g x)
  let I := fun x => ⟪D (u.grad x),φ.grad x⟫_ℝ+⟪h x,φ.value x⟫_ℝ
  let Q := fun x => L*‖φ.grad x‖^2+(1/(2*ε))*‖φ.value x‖^2
  have EI (w : SobolevField n k) (hw : W1 c R 2 w) : Integrable (E w) μ :=
    (density_integrable hL hF hD hLip hw.2.1).add
      (smoothFidelity_integrable hε.le (hw.1.integrable (by norm_num)) hg)
  have EN (w : SobolevField n k) (x : DomainPoint n) : 0 ≤ E w x :=
    add_nonneg (hF _) (smoothFidelity_nonneg _ _ _)
  have hD2 : MemLp (fun x => D (u.grad x)) 2 μ :=
    density_gradient_memLp hDc hLip hu.2.1
  have hh2 : MemLp h 2 μ :=
    fidelityGradient_memLp hε hu.1.aestronglyMeasurable hg.1
  have II : Integrable I μ :=
    (integrable_inner_L2 hD2 hφ.2.1).add (integrable_inner_L2 hh2 hφ.1)
  have QI : Integrable Q μ :=
    (((memLp_two_iff_integrable_sq_norm hφ.2.1.aestronglyMeasurable).mp hφ.2.1).const_mul L).add
      (((memLp_two_iff_integrable_sq_norm hφ.1.aestronglyMeasurable).mp hφ.1).const_mul (1/(2*ε)))
  have QN : 0 ≤ ∫ x, Q x ∂μ := integral_nonneg (fun _ => by dsimp [Q]; positivity)
  have hh (t : ℝ) : 0 ≤ t*(∫ x, I x ∂μ)+t^2*(∫ x, Q x ∂μ) := by
    let w := u.variation φ t
    have hw := hu.variation (by norm_num : (1:ℝ≥0∞) ≤ 2) hφ t
    have hm := hmin w hw
    rw [regularizedCost_real hε.le hL hF hD hLip hg u hu,
      regularizedCost_real hε.le hL hF hD hLip hg w hw] at hm
    have hm' : (∫ x, E u x ∂μ) ≤ ∫ x, E w x ∂μ :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (EN w))).mp hm
    have hp : E w ≤ (fun x => E u x+t*I x+t^2*Q x) := by
      intro x
      have ha := density_taylor_upper hL hD hLip (u.grad x) (φ.grad x) t
      have hb := smoothFidelity_taylor_upper hε (u.value x) (g x) (φ.value x) t
      simp only [E,w,SobolevField.variation_grad,SobolevField.variation_value]
      dsimp [I,Q,h]
      linarith
    have hq := integral_mono (EI w hw)
      (((EI u hu).add (II.const_mul t)).add (QI.const_mul (t^2))) hp
    change (∫ x,E w x ∂μ) ≤ ∫ x,E u x+t*I x+t^2*Q x ∂μ at hq
    have hs1 : (∫ x,E u x+t*I x+t^2*Q x ∂μ) =
        (∫ x,E u x+t*I x ∂μ)+(∫ x,t^2*Q x ∂μ) := by
      simpa only [Pi.add_apply] using
        integral_add ((EI u hu).add (II.const_mul t)) (QI.const_mul (t^2))
    have hs2 : (∫ x,E u x+t*I x ∂μ) = (∫ x,E u x ∂μ)+(∫ x,t*I x ∂μ) := by
      exact integral_add (EI u hu) (II.const_mul t)
    rw [hs1,hs2,integral_const_mul,integral_const_mul] at hq
    linarith
  exact linear_term_zero_of_all_variations QN hh

#print axioms smoothFidelity_hasDerivAt
#print axioms smoothFidelity_taylor_upper
#print axioms weakEuler_of_global_min

end DeGiorgiCartesian
