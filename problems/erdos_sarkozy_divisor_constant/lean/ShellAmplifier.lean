module
public import problems.erdos_sarkozy_divisor_constant.lean.DilationLowMass
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- The LCM-conditioned amplifier needs the inverse moment only on the
selected set, not on all integers below the cutoff. -/
theorem shell_log_gate {A:Set ℕ}{x Y:ℕ}(P:Finset ℕ)(w:ℕ→ℝ)
    (hP:∀p∈P,Nat.Prime p)(hw:∀p∈P,0≤w p∧w p≤1)
    (hx:1<x)(hXY:x<Y)
    (hme:∑p∈P,log (p:ℝ)*w p≤(log (Y:ℝ)-log (x:ℝ))/2)
    {s C:ℝ}(hs:0<s)(hH:0<H A x)
    (hE:(∑a∈(Icc 1 x).filter (·∈A),exp (-s*∑p∈a.primeFactors,ampLog P w p)/(a:ℝ))≤exp C) :
    log (H A x)-log 8+(log (H A x)-log 2-C)/s≤log (D A Y:ℝ) := by
  classical
  let B := (Icc 1 x).filter (·∈A)
  let T:=(log (H A x)-log 2-C)/s
  let low := B.filter (fun a=>∑p∈a.primeFactors,ampLog P w p≤T)
  let high := B.filter (fun a=>¬(∑p∈a.primeFactors,ampLog P w p≤T))
  have hlow : (∑a∈low,(1:ℝ)/a)≤H A x/2 := by
    calc
      _ ≤ ∑a∈low,exp (s*T)*(exp (-s*∑p∈a.primeFactors,ampLog P w p)/(a:ℝ)) := by
        apply sum_le_sum
        intro a ha
        have hh := (mem_filter.mp ha).2
        have ha0 : (0:ℝ)<a := by exact_mod_cast (show 0<a from lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1)
        rw [←mul_div_assoc,←exp_add]
        apply div_le_div_of_nonneg_right _ ha0.le
        rw [←exp_zero]
        exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hh hs.le])
      _ ≤ ∑a∈B,exp (s*T)*(exp (-s*∑p∈a.primeFactors,ampLog P w p)/(a:ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro a ha _
        positivity
      _ ≤ exp (s*T)*exp C := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left hE (exp_pos _).le
      _ = H A x/2 := by
        rw [←exp_add,show s*T+C=log (H A x)-log 2 by dsimp [T];field_simp [hs.ne'];ring,
          exp_sub,exp_log hH,exp_log (by norm_num : (0:ℝ)<2)]
  have hsum : (∑a∈low,(1:ℝ)/a)+(∑a∈high,(1:ℝ)/a)=H A x :=
    sum_filter_add_sum_filter_not B (fun a=>∑p∈a.primeFactors,ampLog P w p≤T) (fun a=>(1:ℝ)/a)
  have hhigh : H A x/2≤∑a∈high,(1:ℝ)/a := by linarith
  have hm : exp T*(H A x/2)≤∑a∈B,ampFactor P w a/a := by
    calc
      _ ≤ exp T*(∑a∈high,(1:ℝ)/a) := mul_le_mul_of_nonneg_left hhigh (exp_pos _).le
      _ ≤ ∑a∈high,ampFactor P w a/a := by
        rw [mul_sum]
        apply sum_le_sum
        intro a ha
        rw [ampFactor_exp P w a hP (fun p hp=>(hw p hp).1),mul_one_div]
        exact div_le_div_of_nonneg_right
          (exp_le_exp.mpr (le_of_not_ge (mem_filter.mp ha).2)) (by positivity)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro a ha _
        rw [ampFactor_exp P w a hP (fun p hp=>(hw p hp).1)]
        positivity
  have h := dilation_divisor_amplifier (A:=A) P w hP hw hx hXY hme
  change (1/4:ℝ)*(∑a∈B,ampFactor P w a/a)≤_ at h
  have HD : exp T*H A x/8≤(D A Y:ℝ) := by linarith
  have hg := log_le_log (show 0<exp T*H A x/8 by positivity) HD
  rw [log_div (by positivity) (by norm_num),log_mul (exp_pos _).ne' hH.ne',log_exp] at hg
  dsimp [T] at hg
  linarith

#print axioms shell_log_gate
end ErdosSarkozySharp
