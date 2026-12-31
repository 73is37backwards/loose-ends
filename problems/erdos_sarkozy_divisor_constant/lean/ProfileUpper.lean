module
public import problems.erdos_sarkozy_divisor_constant.lean.WeightUpper
public import problems.erdos_sarkozy_divisor_constant.lean.ProfileAlgebra
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

theorem profile_score_bound {a ε:ℝ} (ha:IsRoot a) (hε:0≤ε) {n x:ℕ}
    (hn:n∈ProfileSet a ε) (hnx:n≤x) :
    ∑ p∈n.primeFactors,(ell x-ell p) ≤ (profileK a+2*ε)*(ell x)^2 := by
  have hap : 0<a := by linarith [ha.1]
  have hR := profileR_pos hap
  have hn2 : 2≤n := by
    by_contra! h
    interval_cases n <;> simp [ProfileSet,ell] at hn
  have hnl : 0<ell n := hn.2.1
  have hl := ell_mono_from_two hn2 hnx
  have hxl : 0≤ell x := hnl.le.trans hl
  have hcount := (abs_le.mp hn.2.2.2.1).2
  have hc : (n.primeFactors.card:ℝ) ≤ (profileR a+ε)*ell n := by
    apply (div_le_iff₀ hnl).mp
    linarith
  have hmoment := (abs_le.mp hn.2.2.2.2).1
  have hu : (profileU a-ε)*(ell n)^2 ≤ ∑p∈n.primeFactors,ell p := by
    apply (le_div_iff₀ (sq_pos_of_pos hnl)).mp
    linarith
  have hU : profileU a=profileR a/a := (eq_div_iff hap.ne').mpr (by rw [mul_comm, profile_moment_relation ha])
  have hquad : profileR a*ell x*ell n-profileU a*(ell n)^2 ≤ profileK a*(ell x)^2 := by
    rw [hU]
    unfold profileK
    have hh := mul_nonneg (div_nonneg hR.le hap.le) (sq_nonneg (ell n-a*ell x/2))
    field_simp [hap.ne'] at hh ⊢
    nlinarith
  have he1 : ε*ell x*ell n≤ε*(ell x)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hε hxl)]
  have he2 : ε*(ell n)^2≤ε*(ell x)^2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnl.le hl _) hε
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_right hc hxl
  nlinarith

theorem profile_D_bound {a ε:ℝ} (ha:IsRoot a) (hε:0≤ε) {x:ℕ} (hx:2≤x) :
    (D (ProfileSet a ε) x:ℝ) ≤ exp ((profileK a+2*ε)*(ell x)^2+1) := by
  unfold D
  -- lift the finite supremum to a real inequality
  have h : ∀ N∈Icc 1 x,(d (ProfileSet a ε) N:ℝ)≤exp ((profileK a+2*ε)*(ell x)^2+1) := by
    intro N hN
    exact weighted_divisor_bound (mem_Icc.mp hN).1 hx (mem_Icc.mp hN).2 _ (fun n hn=>hn.1)
      (fun n hn hd=>profile_score_bound ha hε hn ((Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hN).1 : 0<N) hd).trans (mem_Icc.mp hN).2))
  obtain ⟨N,hN,he⟩ := Finset.exists_mem_eq_sup (Icc 1 x) (show (Icc 1 x).Nonempty from ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩) (d (ProfileSet a ε))
  rw [he]
  exact h N hN

#print axioms profile_score_bound
#print axioms profile_D_bound
end ErdosSarkozySharp
