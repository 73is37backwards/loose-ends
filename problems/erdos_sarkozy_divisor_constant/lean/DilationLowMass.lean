module
public import problems.erdos_sarkozy_divisor_constant.lean.DilationAmplifier
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators Classical

theorem dilation_high_mass_divisor {A:Set ℕ} {x Y:ℕ} (P:Finset ℕ)(w:ℕ→ℝ)
    (hP:∀p∈P,Nat.Prime p) (hw:∀p∈P,0≤w p∧w p≤1)
    (hx:1<x)(hXY:x<Y)
    (hme:∑p∈P,log (p:ℝ)*w p≤(log (Y:ℝ)-log (x:ℝ))/2)
    {T:ℝ} (hlow:lowMass x (ampLog P w) T≤H A x/2) :
    exp T*H A x/8≤(D A Y:ℝ) := by
  classical
  let B := (Icc 1 x).filter (·∈A)
  let low := B.filter (fun a=>∑p∈a.primeFactors,ampLog P w p≤T)
  let high := B.filter (fun a=>¬(∑p∈a.primeFactors,ampLog P w p≤T))
  have hs : (∑a∈low,(1:ℝ)/a)+(∑a∈high,(1:ℝ)/a)=H A x := by
    exact sum_filter_add_sum_filter_not B (fun a=>∑p∈a.primeFactors,ampLog P w p≤T) (fun a=>(1:ℝ)/a)
  have hlow' : (∑a∈low,(1:ℝ)/a)≤lowMass x (ampLog P w) T := by
    unfold lowMass
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
    · intro a ha _
      positivity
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
  linarith


theorem dilation_log_gate {A:Set ℕ}{x Y:ℕ}(P:Finset ℕ)(w:ℕ→ℝ)
    (hP:∀p∈P,Nat.Prime p)(hw:∀p∈P,0≤w p∧w p≤1)
    (hx:1<x)(hXY:x<Y)
    (hme:∑p∈P,log (p:ℝ)*w p≤(log (Y:ℝ)-log (x:ℝ))/2)
    {s C:ℝ}(hs:0<s)(hH:0<H A x)
    (hE:(∏p∈x.primesLE,(1+exp (-s*ampLog P w p)/((p:ℝ)-1)))≤exp C) :
    log (H A x)-log 8+(log (H A x)-log 2-C)/s≤log (D A Y:ℝ) := by
  let T:=(log (H A x)-log 2-C)/s
  have hlow : lowMass x (ampLog P w) T≤H A x/2 := by
    calc
      _≤exp (s*T)*∏p∈x.primesLE,(1+exp (-s*ampLog P w p)/((p:ℝ)-1)) := lowMass_bound x (ampLog P w) hs.le
      _≤exp (s*T)*exp C := mul_le_mul_of_nonneg_left hE (exp_pos _).le
      _=H A x/2 := by
        rw [←exp_add,show s*T+C=log (H A x)-log 2 by dsimp [T]; field_simp [hs.ne']; ring,
          exp_sub,exp_log hH,exp_log (by norm_num : (0:ℝ)<2)]
  have HD := dilation_high_mass_divisor (A:=A) P w hP hw hx hXY hme hlow
  have H := log_le_log (show 0<exp T*H A x/8 by positivity) HD
  rw [log_div (by positivity) (by norm_num),log_mul (exp_pos _).ne' hH.ne',log_exp] at H
  dsimp [T] at H
  linarith

#print axioms dilation_high_mass_divisor
#print axioms dilation_log_gate
end ErdosSarkozySharp
