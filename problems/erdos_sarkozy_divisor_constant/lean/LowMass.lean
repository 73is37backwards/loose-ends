module
public import problems.erdos_sarkozy_divisor_constant.lean.Euler
public import problems.erdos_sarkozy_divisor_constant.lean.Amplifier
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators Classical

noncomputable def lowMass (y:ℕ) (g:ℕ→ℝ) (T:ℝ) : ℝ :=
  ∑ a∈(Icc 1 y).filter (fun a=>∑p∈a.primeFactors,g p≤T), (1:ℝ)/a

theorem lowMass_bound (y:ℕ) (g:ℕ→ℝ) {s T:ℝ} (hs:0≤s) :
    lowMass y g T ≤ exp (s*T)*∏p∈y.primesLE,(1+exp (-s*g p)/((p:ℝ)-1)) := by
  classical
  let B := (Icc 1 y).filter (fun a=>∑p∈a.primeFactors,g p≤T)
  let z : ℕ→ℝ := fun p=>exp (-s*g p)
  have heq : ∀a:ℕ, (∏p∈a.primeFactors,z p)=exp (-s*∑p∈a.primeFactors,g p) := by
    intro a
    unfold z
    rw [←Real.exp_sum,←Finset.mul_sum]
  change ∑a∈B,(1:ℝ)/a≤_
  calc
    _ ≤ ∑a∈B, exp (s*T)*((∏p∈a.primeFactors,z p)/a) := by
      apply sum_le_sum
      intro a ha
      have hh := (mem_filter.mp ha).2
      have ha0 : (0:ℝ)<a := by exact_mod_cast (show 0<a from lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp (mem_filter.mp ha).1).1)
      rw [heq,←mul_div_assoc,←exp_add]
      apply div_le_div_of_nonneg_right _ ha0.le
      rw [←exp_zero]
      exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hh hs])
    _ ≤ ∑a∈Icc 1 y,exp (s*T)*((∏p∈a.primeFactors,z p)/a) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro a ha _
      rw [heq]
      positivity
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_harmonic_le y z (fun p _=>(exp_pos _).le)) (exp_pos _).le

noncomputable def ampLog (P:Finset ℕ) (w:ℕ→ℝ) (p:ℕ) : ℝ :=
  if p∈P then log (1+((p:ℝ)-1)*w p) else 0

theorem ampFactor_exp (P:Finset ℕ) (w:ℕ→ℝ) (a:ℕ)
    (hP:∀p∈P,Nat.Prime p) (hw:∀p∈P,0≤w p) :
    ampFactor P w a=exp (∑p∈a.primeFactors,ampLog P w p) := by
  classical
  have heq : a.primeFactors.filter (·∈P)=P∩a.primeFactors := by
    ext p
    simp [and_comm]
  unfold ampFactor ampLog
  rw [←heq,←sum_filter,Real.exp_sum]
  apply prod_congr rfl
  intro p hp
  have hpP := (mem_filter.mp hp).2
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (hP p hpP).one_lt.le
  exact (exp_log (by nlinarith [hw p hpP] : 0<1+((p:ℝ)-1)*w p)).symm

theorem high_mass_divisor {A:Set ℕ} {x y:ℕ} (P:Finset ℕ)(w:ℕ→ℝ)
    (hP:∀p∈P,Nat.Prime p) (hw:∀p∈P,0≤w p∧w p≤1)
    (hx:1<x)(hy0:1≤y)(hy:y^8≤x)
    (hme:∑p∈P,log (p:ℝ)*w p≤log (x:ℝ)/8)
    {T:ℝ} (hlow:lowMass y (ampLog P w) T≤H A y/2) :
    exp T*H A y/8≤(D A x:ℝ) := by
  classical
  let B := (Icc 1 y).filter (·∈A)
  let low := B.filter (fun a=>∑p∈a.primeFactors,ampLog P w p≤T)
  let high := B.filter (fun a=>¬(∑p∈a.primeFactors,ampLog P w p≤T))
  have hs : (∑a∈low,(1:ℝ)/a)+(∑a∈high,(1:ℝ)/a)=H A y := by
    exact sum_filter_add_sum_filter_not B (fun a=>∑p∈a.primeFactors,ampLog P w p≤T) (fun a=>(1:ℝ)/a)
  have hlow' : (∑a∈low,(1:ℝ)/a)≤lowMass y (ampLog P w) T := by
    unfold lowMass
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
    · intro a ha _
      positivity
  have hhigh : H A y/2≤∑a∈high,(1:ℝ)/a := by linarith
  have hm : exp T*(H A y/2)≤∑a∈B,ampFactor P w a/a := by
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
  have h := divisor_amplifier (A:=A) P w hP hw hx hy0 hy hme
  change (1/4:ℝ)*(∑a∈B,ampFactor P w a/a)≤_ at h
  linarith

#print axioms lowMass_bound
#print axioms ampFactor_exp
#print axioms high_mass_divisor
end ErdosSarkozySharp
