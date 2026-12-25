module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory Set Real
open scoped ENNReal

/-- Shape m+1, rate one: this version has an elementary polynomial density. -/
def gamma (m : ℕ) (x : ℝ) : ℝ :=
  if 0≤x then x^m * Real.exp (-x) / (m.factorial:ℝ) else 0
def gammaPeak (m : ℕ) : ℝ := gamma m m

@[fun_prop] theorem gamma_measurable (m : ℕ) : Measurable (gamma m) := by
  unfold gamma; exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem gamma_nonneg (m : ℕ) (x : ℝ) : 0≤gamma m x := by
  unfold gamma
  split_ifs with h
  · positivity
  · exact le_rfl

theorem gamma_integral (m : ℕ) : ∫ x, gamma m x = 1 := by
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(m:ℝ)+1) (r:=1) (by positivity) (by norm_num)
  rw [show (m:ℝ)+1-1=(m:ℝ) by ring] at H
  simp only [Real.rpow_natCast,one_mul,one_div_one,Real.one_rpow,Real.Gamma_nat_eq_factorial,one_mul] at H
  have E : gamma m = (Ici (0:ℝ)).indicator (fun x=>x^m * Real.exp (-x)/(m.factorial:ℝ)) := by
    funext x
    by_cases h:0≤x <;> simp [gamma,h]
  rw [E,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_div,H]
  exact div_self (by positivity : (m.factorial:ℝ)≠0)

theorem gamma_integrable (m : ℕ) : Integrable (gamma m) volume :=
  Integrable.of_integral_ne_zero (gamma_integral m ▸ one_ne_zero)

theorem gammaPeak_pos (m : ℕ) : 0<gammaPeak m := by
  unfold gammaPeak gamma
  rw [ite_eq_left (by positivity : 0≤(m:ℝ))]
  by_cases hm:m=0
  · subst m; norm_num
  · have hm' : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    positivity

theorem gamma_mode (m:ℕ) (x:ℝ) : gamma m x≤gammaPeak m := by
  by_cases hx:0≤x
  · unfold gammaPeak gamma
    rw [ite_eq_left hx,ite_eq_left (Nat.cast_nonneg _)]
    by_cases hm:m=0
    · subst m
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,Nat.cast_zero,neg_zero,Real.exp_zero]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    · have hM : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      by_cases hx0:x=0
      · subst x; rw [zero_pow hm,zero_mul,zero_div]; positivity
      have hx' : 0<x := lt_of_le_of_ne hx (Ne.symm hx0)
      have H := Real.log_le_sub_one_of_pos (div_pos hx' hM)
      rw [Real.log_div hx'.ne' hM.ne'] at H
      have H' := mul_le_mul_of_nonneg_left H hM.le
      have Hd : (m:ℝ)*(x/(m:ℝ)-1)=x-(m:ℝ) := by field_simp [hM.ne']
      rw [Hd] at H'
      have H'' : (m:ℝ)*Real.log x-x ≤ (m:ℝ)*Real.log m-m := by nlinarith only [H']
      apply div_le_div_of_nonneg_right _ (by positivity)
      have he := Real.exp_le_exp.mpr H''
      simp only [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log hx',Real.exp_log hM] at he
      exact he
  · have h := gammaPeak_pos m
    unfold gamma
    simp [hx,h.le]

/-- The two gamma arguments in the split proof are complementary barycenters.
Their product of powers is at least the product at the outside pair. -/
theorem gamma_product_split (m:ℕ) (r w:ℝ) (hr:0≤r) (hr1:r≤1) :
    gamma m ((1-r)*(m:ℝ)+r*w) * gamma m w ≥
      gammaPeak m * gamma m ((1+r)*w-r*(m:ℝ)) := by
  let y := (1+r)*w-r*(m:ℝ)
  let v := (1-r)*(m:ℝ)+r*w
  by_cases hy:0≤y
  · have hm : 0≤(m:ℝ) := Nat.cast_nonneg _
    have hw : 0≤w := by dsimp [y] at hy; nlinarith [mul_nonneg hr hm]
    have hv : 0≤v := by dsimp [v]; positivity
    have H : (m:ℝ)*y≤v*w := by
      dsimp [v,y]; nlinarith only [mul_nonneg hr (sq_nonneg (w-(m:ℝ)))]
    have he : -v + -w = -(m:ℝ) + -y := by dsimp [v,y]; ring
    change gamma m m * gamma m y ≤ gamma m v * gamma m w
    rw [gamma,gamma,gamma,gamma,ite_eq_left hm,ite_eq_left hy,ite_eq_left hv,ite_eq_left hw]
    have P := pow_le_pow_left₀ (mul_nonneg hm hy) H m
    have hpos : 0 < (m.factorial:ℝ) := by positivity
    field_simp [hpos.ne']
    rw [show (m:ℝ)^m * Real.exp (-(m:ℝ)) * y^m*Real.exp (-y) =
      ((m:ℝ)*y)^m*Real.exp (-(m:ℝ)+ -y) by rw [Real.exp_add,mul_pow]; ring]
    rw [show v^m * Real.exp (-v) * w^m * Real.exp (-w) =
      (v*w)^m*Real.exp (-v + -w) by rw [Real.exp_add,mul_pow]; ring,he]
    exact mul_le_mul_of_nonneg_right P (Real.exp_pos _).le
  · change gamma m ((1-r)*(m:ℝ)+r*w) * gamma m w ≥ gammaPeak m * gamma m y
    have hy0 : gamma m y=0 := by simp [gamma,hy]
    rw [hy0,mul_zero]
    exact mul_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _)

end ReverseRogozin
#print axioms ReverseRogozin.gamma_integral
#print axioms ReverseRogozin.gamma_mode
#print axioms ReverseRogozin.gamma_product_split
