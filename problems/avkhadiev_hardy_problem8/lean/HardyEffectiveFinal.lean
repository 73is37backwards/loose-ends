module
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalOperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
namespace HardyEffectiveFinal
noncomputable section
set_option maxRecDepth 20000

def D : ℝ := 2^580
def alpha : ℝ := (2:ℝ)^(-32:ℤ)
def A : ℝ := (1+alpha)/(1-alpha)
def E (p : ℝ) : ℝ := Real.exp (40*D/p)

theorem exp_linear_upper (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp x ≤ 1+2*x := by
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hx]))).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]

theorem constants_bound (p : ℝ) (hp : (2:ℝ)^640 ≤ p) :
    0 < E p ∧ E p ≤ 2 ∧ E p^2 ≤ 1+(2:ℝ)^(-52:ℤ) ∧ 0 < A ∧ A ≤ 1+(2:ℝ)^(-30:ℤ) ∧
    0 ≤ D/p ∧ D/p ≤ (2:ℝ)^(-60:ℤ) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hD : 0 < D := by unfold D; positivity
  have hq : D/p ≤ (2:ℝ)^(-60:ℤ) := by
    calc
      D/p ≤ D/(2:ℝ)^640 := div_le_div_of_nonneg_left hD.le (by positivity) hp
      _ = _ := by
        unfold D
        rw [show (640:ℕ)=580+60 by decide, pow_add, div_mul_eq_div_div, div_self (by positivity : (2:ℝ)^580 ≠ 0)]
        norm_num
  have hq0 : 0 ≤ D/p := div_nonneg hD.le hp0.le
  have h40 : 0 ≤ 40*D/p := by positivity
  have h80 : 0 ≤ 80*D/p := by positivity
  have h40u : 40*D/p ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 40)
    rw [← mul_div_assoc] at hh
    norm_num at hh
    linarith
  have h80u : 80*D/p ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 80)
    rw [← mul_div_assoc] at hh
    norm_num at hh
    linarith
  have hE := exp_linear_upper (40*D/p) h40 h40u
  have hE' := exp_linear_upper (80*D/p) h80 h80u
  refine ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, hq0,hq⟩
  · unfold E
    have hh := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 80)
    rw [← mul_div_assoc] at hh
    have harg : 2*(40*D/p)=80*D/p := by ring
    rw [harg] at hE
    exact hE.trans (by norm_num at hh ⊢; linarith)
  · unfold E
    rw [← Real.exp_nat_mul]
    have harg : (↑(2:ℕ):ℝ)*(40*D/p)=80*D/p := by push_cast; ring
    rw [harg]
    have hh := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 160)
    rw [← mul_div_assoc] at hh
    have harg' : 2*(80*D/p)=160*D/p := by ring
    rw [harg'] at hE'
    exact hE'.trans (by norm_num at hh ⊢; linarith)
  · unfold A alpha
    norm_num
  · unfold A alpha
    norm_num

theorem premium_lower (p Z : ℝ) (hp : (2:ℝ)^640 ≤ p) (hZ : (2:ℝ)^(-14:ℤ) < Real.log Z) :
    (2:ℝ)^(-15:ℤ) < Real.log Z - (2:ℝ)^22/p := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hh : (2:ℝ)^22/p ≤ (2:ℝ)^(-16:ℤ) := by
    calc
      (2:ℝ)^22/p ≤ (2:ℝ)^22/(2:ℝ)^640 := div_le_div_of_nonneg_left (by positivity) (by positivity) hp
      _ ≤ (2:ℝ)^22/(2:ℝ)^38 := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
      _ ≤ _ := by norm_num
  norm_num at hh hZ ⊢
  linarith

theorem ratio_upper (L δ : ℝ) (hL0 : 0 ≤ L) (hL : L ≤ 180) (hδ : (2:ℝ)^(-15:ℤ) < δ) :
    L/(L+δ) ≤ 1-(2:ℝ)^(-23:ℤ) := by
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos hL0 hδ0)).2
  norm_num at hδ ⊢
  linarith

/-- Final numerical coefficient, with all constants at the explicit threshold. -/
theorem final_coefficient (p Z L : ℝ) (hp : (2:ℝ)^640 ≤ p)
    (hZ : (2:ℝ)^(-14:ℤ) < Real.log Z) (hL0 : 0 ≤ L) (hL : L ≤ 180) :
    E p^2*A*(L/(L+Real.log Z-(2:ℝ)^22/p)) + 3*D*E p/p ≤ 1-(2:ℝ)^(-24:ℤ) := by
  obtain ⟨hE0,hE,hE2,hA0,hA,hq0,hq⟩ := constants_bound p hp
  have hδ := premium_lower p Z hp hZ
  let δ := Real.log Z-(2:ℝ)^22/p
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  have hden : 0 < L+δ := add_pos_of_nonneg_of_pos hL0 hδ0
  have hr0 : 0 ≤ L/(L+δ) := div_nonneg hL0 hden.le
  have hr := ratio_upper L δ hL0 hL hδ
  have hh := mul_le_mul (mul_le_mul hE2 hA hA0.le (by positivity)) hr hr0 (by positivity)
  have heq : L+Real.log Z-(2:ℝ)^22/p = L+δ := by dsimp [δ]; ring
  rw [heq]
  have ht := mul_le_mul hq hE hE0.le (by positivity)
  calc
    _ ≤ (1+(2:ℝ)^(-52:ℤ))*(1+(2:ℝ)^(-30:ℤ))*(1-(2:ℝ)^(-23:ℤ)) + 6*(2:ℝ)^(-60:ℤ) := by
      have ht' : 3*D*E p/p ≤ 6*(2:ℝ)^(-60:ℤ) := by
        have h := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)
        calc
          _ = 3*(D/p*E p) := by ring
          _ ≤ 3*((2:ℝ)^(-60:ℤ)*2) := h
          _ = _ := by ring
      exact add_le_add hh ht'
    _ ≤ _ := by norm_num

/-- Exact per-test conclusion from C, D and E; includes the zero-gradient
case, so no division by the gradient norm is needed. -/
theorem per_test_bound (p Z L B U V G : ℝ) (hp : (2:ℝ)^640 ≤ p)
    (hZ : (2:ℝ)^(-14:ℤ) < Real.log Z) (hL0 : 0 ≤ L) (hL : L ≤ 180)
    (hV : 0 ≤ V) (hG : 0 ≤ G)
    (hC : (L+Real.log Z-(2:ℝ)^22/p)/p ≤ 1-B)
    (hD : (1-B)*V ≤ E p*A*L*G)
    (hE : U ≤ E p*(V+3*D*G)) :
    U ≤ p*(1-(2:ℝ)^(-24:ℤ))*G := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hδ := premium_lower p Z hp hZ
  let N := L+Real.log Z-(2:ℝ)^22/p
  have hN : 0 < N := by dsimp [N]; linarith [show 0 < (2:ℝ)^(-15:ℤ) by positivity]
  have hE0 : 0 < E p := Real.exp_pos _
  have hV' : V ≤ (E p*A*L*G)*p/N := by
    have hh := (mul_le_mul_of_nonneg_right hC hV).trans hD
    change N/p*V ≤ _ at hh
    apply (le_div_iff₀ hN).2
    rw [div_mul_eq_mul_div] at hh
    exact (by simpa only [mul_comm N V] using (div_le_iff₀ hp0).1 hh)
  calc
    U ≤ E p*(((E p*A*L*G)*p/N)+3*D*G) :=
      hE.trans (mul_le_mul_of_nonneg_left (add_le_add_left hV' _) hE0.le)
    _ = p*(E p^2*A*(L/N)+3*D*E p/p)*G := by
      field_simp [hp0.ne',hN.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (final_coefficient p Z L hp hZ hL0 hL) hp0.le) hG

#print axioms exp_linear_upper
#print axioms constants_bound
#print axioms premium_lower
#print axioms ratio_upper
#print axioms final_coefficient
#print axioms per_test_bound
end
end HardyEffectiveFinal

end AvkhadievHardyProblem8
