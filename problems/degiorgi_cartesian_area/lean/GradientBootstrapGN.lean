module

public import problems.degiorgi_cartesian_area.lean.GradientBootstrapScaling
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Set Metric
open scoped ENNReal

/-- The classical Gagliardo–Nirenberg exponent for ∇u in L∞ from u in L∞ and
D²u in Lᵖ, with p>n. -/
noncomputable def gnExponent (n : ℕ) (p : ℝ≥0∞) : ℝ := 1/(2-(n:ℝ)/p.toReal)

/-- Classical unit-ball interpolation, with actual W²,p and continuous representative
hypotheses and no PDE restriction (Nirenberg, 1959, equations (2.2)/(2.3), Remark 5). -/
def UnitGN (n k : ℕ) (p : ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ (u : SobolevField n k) (H : DomainPoint n → HessMat n k),
    W2 0 1 p u H → ContinuousOn u.value (closedBall 0 1) →
    ContinuousOn u.grad (closedBall 0 1) →
    (∀ x ∈ closedBall 0 1, ‖u.value x‖ ≤ 1) →
    ∀ x ∈ closedBall 0 1, ‖u.grad x‖ ≤ C*(1+(normP 0 1 p H)^gnExponent n p)

/-- In the required range, the GN exponent is strictly between zero and one. -/
theorem gnExponent_bounds {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤) :
    0 < gnExponent n p ∧ gnExponent n p < 1 := by
  have hp0 : p ≠ 0 := ne_of_gt ((show 0 ≤ (n : ℝ≥0∞) from zero_le).trans_lt hp)
  have hpR := ENNReal.toReal_pos hp0 hptop
  have hnp := (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top n) hptop).2 hp
  rw [ENNReal.toReal_natCast] at hnp
  have hl : (n:ℝ)/p.toReal < 1 := (div_lt_iff₀ hpR).2 (by simpa using hnp)
  unfold gnExponent
  have hd : 0 < 2-(n:ℝ)/p.toReal := by linarith
  exact ⟨one_div_pos.mpr hd,(div_lt_iff₀ hd).2 (by linarith)⟩

/-- Exact scalar homogeneity of the actual Lp norm. -/
theorem normP_const_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : DomainPoint n) (R : ℝ) (p : ℝ≥0∞) (a : ℝ) (f : DomainPoint n → E) :
    normP c R p (fun x => a • f x) = ‖a‖ * normP c R p f := by
  unfold normP
  change (eLpNorm (a • f) p (ballMeasure c R)).toReal = _
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm]

/-- Exact scaling of the Hessian norm under spatial dilation to the unit ball. -/
theorem normP_affineHess_unit {n k : ℕ} {p : ℝ≥0∞} (I : GradientBootstrapScalingInputs n k p)
    (c : DomainPoint n) {R : ℝ} (hR : 0 < R) (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (H : DomainPoint n → HessMat n k) (hH : MemLp H p (ballMeasure c R)) :
    normP 0 1 p (affineHess c R 1 H) =
      R^(2-(n:ℝ)/p.toReal) * normP c R p H := by
  have h := I.normP_pullback c R R hR hR (HessMat n k) p H hp0 hptop hH
  rw [div_self hR.ne'] at h
  unfold affineHess
  rw [normP_const_smul,h,one_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_natCast R 2]
  rw [← mul_assoc,← Real.rpow_add hR]
  norm_num [sub_eq_add_neg]

/-- The unit-ball interpolation bound scales to every ball of radius≥1 without
worsening its constant. This is the scale cancellation at exponent 1/(2−n/p). -/
theorem gn_large_ball {n k : ℕ} {p : ℝ≥0∞} (I : GradientBootstrapScalingInputs n k p)
    {C : ℝ} (hGN : UnitGN n k p C) (hpexp : (n : ℝ≥0∞) < p) (hpfinite : p ≠ ⊤)
    (c : DomainPoint n) {R : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (u : SobolevField n k) (H : DomainPoint n → HessMat n k)
    (hstate : NeumannState c R p u H) (hSmall : ∀ x ∈ closedBall c R, ‖u.value x‖ ≤ 1) :
    ∀ x ∈ closedBall c R, ‖u.grad x‖ ≤ C*(1+(normP c R p H)^gnExponent n p) := by
  have hR0 : 0 < R := by linarith
  have hp0 : p ≠ 0 := ne_of_gt ((show 0 ≤ (n : ℝ≥0∞) from zero_le).trans_lt hpexp)
  let v := affineField c R 1 u
  let J := affineHess c R 1 H
  have hv := affine_neumannState I c 1 hR0 hR0 u H hstate
  rw [div_self hR0.ne'] at hv
  change NeumannState 0 1 p v J at hv
  have hvSmall : ∀ y ∈ closedBall (0 : DomainPoint n) 1, ‖v.value y‖ ≤ 1 := by
    intro y hy
    have hy' : y ∈ closedBall (0 : DomainPoint n) (R/R) := by rwa [div_self hR0.ne']
    exact (by simpa [v,affineField] using hSmall _ ((affinePoint_closedBall c hR0 y).mp hy'))
  have hGNv := hGN v J hv.1 hv.2.2.1.continuousOn hv.2.2.2.1 hvSmall
  have hPow : (normP 0 1 p J)^gnExponent n p =
      R*(normP c R p H)^gnExponent n p := by
    rw [show J = affineHess c R 1 H from rfl, normP_affineHess_unit I c hR0 hp0 hpfinite H hstate.1.2.1,
      Real.mul_rpow (Real.rpow_nonneg hR0.le _) (show 0 ≤ normP c R p H from ENNReal.toReal_nonneg)]
    congr 1
    have hpR := ENNReal.toReal_pos hp0 hpfinite
    have hnp := (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top n) hpfinite).2 hpexp
    rw [ENNReal.toReal_natCast] at hnp
    have hd : 0 < 2-(n:ℝ)/p.toReal := by
      have := (div_lt_iff₀ hpR).2 (by simpa using hnp : (n:ℝ)<1*p.toReal)
      linarith
    unfold gnExponent
    rw [← Real.rpow_mul hR0.le,one_div,mul_inv_cancel₀ hd.ne',Real.rpow_one]
  intro x hx
  obtain ⟨y,hy,he⟩ := affinePoint_closedBall_surj c hR0 x hx
  have hy' : y ∈ closedBall (0 : DomainPoint n) 1 := by simpa [div_self hR0.ne'] using hy
  have h := hGNv y hy'
  change ‖(1*R) • u.grad (affinePoint c R y)‖ ≤ _ at h
  rw [one_mul,he,norm_smul,Real.norm_eq_abs,abs_of_pos hR0,hPow] at h
  apply (le_of_mul_le_mul_left ?_ hR0)
  calc R*‖u.grad x‖ ≤ C*(1+R*(normP c R p H)^gnExponent n p) := h
       _ ≤ R*(C*(1+(normP c R p H)^gnExponent n p)) := by nlinarith [mul_nonneg hC (show 0≤R-1 by linarith)]

/-- Elementary scalar closure of the interpolation bootstrap. A sublinear
exponent cannot sustain arbitrarily large S in S≤C(1+(L(1+S))^a). -/
theorem sublinear_bootstrap_bound {C L a : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ K > 0, ∀ S ≥ 0, S ≤ C*(1+(L*(1+S))^a) → S ≤ K := by
  let Q := 2*C*(2*L)^a+1
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    have ht : 0 ≤ 2*C*(2*L)^a := by positivity
    linarith
  have hQ0 : 0 ≤ Q := by linarith
  let K := max 1 (max (2*C) (Q^((1-a)⁻¹)))+1
  refine ⟨K,by dsimp [K]; linarith [le_max_left (1:ℝ) (max (2*C) (Q^((1-a)⁻¹)))],?_⟩
  intro S hS hineq
  by_contra! hKS
  have hK1 : 1 < S := by dsimp [K] at hKS; linarith [le_max_left (1:ℝ) (max (2*C) (Q^((1-a)⁻¹)))]
  have hKC : 2*C < S := by
    have h := (le_max_left (2*C) (Q^((1-a)⁻¹))).trans (le_max_right (1:ℝ) (max (2*C) (Q^((1-a)⁻¹))))
    dsimp [K] at hKS
    linarith
  have hKQ : Q^((1-a)⁻¹) < S := by
    have h := (le_max_right (2*C) (Q^((1-a)⁻¹))).trans (le_max_right (1:ℝ) (max (2*C) (Q^((1-a)⁻¹))))
    dsimp [K] at hKS
    linarith
  have ha : 0 < 1-a := by linarith
  have hS0 : 0 < S := by linarith
  have hQpow : Q < S^(1-a) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hQ0 _) hKQ ha
    rwa [Real.rpow_inv_rpow hQ0 ha.ne'] at h
  have hterm : 2*C*(2*L)^a * S^a < S := by
    have hlt : 2*C*(2*L)^a < S^(1-a) := by dsimp [Q] at hQpow; linarith
    have hm := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hS0 a)
    rw [← Real.rpow_add hS0,show 1-a+a=1 by ring,Real.rpow_one] at hm
    exact hm
  have hbase : L*(1+S) ≤ (2*L)*S := by nlinarith [mul_nonneg hL (show 0≤S-1 by linarith)]
  have hpow := Real.rpow_le_rpow (by positivity : 0≤L*(1+S)) hbase ha0.le
  rw [Real.mul_rpow (by positivity) hS] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hC
  nlinarith

end DeGiorgiCartesian
