module
public import problems.erdos_sarkozy_divisor_constant.lean.Scalar
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace ErdosSarkozySharp
open Real

/-- Rational enclosure for the unique root, obtained using only the certified
bounds on log 5 and the elementary inequality 1+x ≤ exp x. -/
theorem root_rational_bounds {a:ℝ} (ha:IsRoot a) :
    (1.5935:ℝ)<a ∧ a<1.59375 := by
  let l:ℝ := 1.5935
  let u:ℝ := 1.59375
  let f : ℝ→ℝ := fun x => (2-x)*exp x
  have hc : Continuous f := by fun_prop
  have hl : 2<f l := by
    have hex : 5*exp (l-log 5)=exp l := by
      rw [exp_sub,exp_log (by norm_num : (0:ℝ)<5)]
      ring
    have ht : 1+l-log 5 ≤ exp (l-log 5) := by
      linarith [add_one_le_exp (l-log 5)]
    calc
      (2:ℝ)<(2-l)*5*(1+l-log 5) := by
        dsimp [l]
        linarith [log_five_lt_d9]
      _≤(2-l)*5*exp (l-log 5) :=
        mul_le_mul_of_nonneg_left ht (by norm_num [l])
      _=f l := by rw [mul_assoc,hex]
  have hu : f u<2 := by
    have hp : 0<1+log 5-u := by dsimp [u]; linarith [log_five_gt_d9]
    have he : exp u ≤ 5/(1+log 5-u) := by
      apply (le_div_iff₀ hp).mpr
      have ht : 1+log 5-u ≤ exp (log 5-u) := by
        linarith [add_one_le_exp (log 5-u)]
      calc
        _≤exp u*exp (log 5-u) := mul_le_mul_of_nonneg_left ht (exp_pos _).le
        _=5 := by
          rw [←exp_add,show u+(log 5-u)=log 5 by ring, exp_log (by norm_num : (0:ℝ)<5)]
    calc
      f u≤(2-u)*(5/(1+log 5-u)) := mul_le_mul_of_nonneg_left he (by norm_num [u])
      _<2 := by
        rw [←mul_div_assoc]
        apply (div_lt_iff₀ hp).mpr
        dsimp [u]
        linarith [log_five_gt_d9]
  have hi : (2:ℝ)∈Set.Icc (f u) (f l) := ⟨hu.le,hl.le⟩
  have hle : l≤u := by norm_num [l,u]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hle hc.continuousOn hi
  have hrl : l<r := lt_of_le_of_ne hr.1 (by intro h; rw [←h] at he; linarith)
  have hru : r<u := lt_of_le_of_ne hr.2 (by intro h; rw [h] at he; linarith)
  have hrRoot : IsRoot r := ⟨by dsimp [l] at hrl; linarith,
    by dsimp [u] at hru; linarith,he⟩
  obtain ⟨z,hz,huniq⟩ := exists_unique_root
  have har : a=r := (huniq a ha).trans (huniq r hrRoot).symm
  rw [har]
  exact ⟨hrl,hru⟩

theorem sharpConstant_simplified {a:ℝ} (ha:IsRoot a) :
    sharpConstant a=a*(2-a)*exp 2/16 := by
  have ha0 : 0<a := by linarith [ha.1]
  have hne : exp a-1≠0 := (sub_pos.mpr (one_lt_exp_iff.mpr ha0)).ne'
  have he : (2-a)*(exp a-1)=a := by nlinarith [ha.2.2]
  have hem : a^2=a*(2-a)*(exp a-1) := by rw [mul_assoc,he,pow_two]
  unfold sharpConstant
  rw [hem]
  field_simp [hne]

/-- A certified decimal enclosure. In particular the sharp constant is about
0.29908, rather than either of the historical constants. -/
theorem sharpConstant_rational_bounds {a:ℝ} (ha:IsRoot a) :
    (0.299:ℝ)<sharpConstant a ∧ sharpConstant a<0.300 := by
  obtain ⟨hl,hu⟩ := root_rational_bounds ha
  have hPlo : (1.59375:ℝ)*(2-1.59375)<a*(2-a) := by
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1.59375+a-2 by linarith [ha.1])]
  have hPhi : a*(2-a)<(1.5935:ℝ)*(2-1.5935) := by
    nlinarith [mul_pos (sub_pos.mpr hl) (show 0<1.5935+a-2 by linarith [ha.1])]
  have heLo : (2.7182818283:ℝ)^2<exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [mul_pos (sub_pos.mpr exp_one_gt_d9)
      (show 0<exp 1+2.7182818283 by linarith [exp_pos 1])]
  have heHi : exp 2<(2.7182818286:ℝ)^2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [mul_pos (sub_pos.mpr exp_one_lt_d9)
      (show 0<exp 1+2.7182818286 by linarith [exp_pos 1])]
  have hpos : 0<a*(2-a) := mul_pos (by linarith [ha.1]) (by linarith [ha.2.1])
  rw [sharpConstant_simplified ha]
  constructor
  · calc
      (0.299:ℝ)<(1.59375:ℝ)*(2-1.59375)*(2.7182818283)^2/16 := by norm_num
      _≤a*(2-a)*exp 2/16 := div_le_div_of_nonneg_right
        (mul_le_mul hPlo.le heLo.le (by norm_num) hpos.le) (by norm_num)
  · calc
      a*(2-a)*exp 2/16 ≤ (1.5935:ℝ)*(2-1.5935)*(2.7182818286)^2/16 :=
        div_le_div_of_nonneg_right
          (mul_le_mul hPhi.le heHi.le (exp_pos _).le (by norm_num)) (by norm_num)
      _<0.300 := by norm_num

theorem sharpConstant_historical_improvement {a:ℝ} (ha:IsRoot a) :
    exp 1/16<sharpConstant a ∧ sharpConstant a<exp 1/8 := by
  obtain ⟨hl,hu⟩:=sharpConstant_rational_bounds ha
  exact ⟨by linarith [exp_one_lt_d9],by linarith [exp_one_gt_d9]⟩

#print axioms root_rational_bounds
#print axioms sharpConstant_rational_bounds
#print axioms sharpConstant_historical_improvement
end ErdosSarkozySharp
