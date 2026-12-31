module
public import problems.erdos_sarkozy_divisor_constant.lean.Profile
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

noncomputable def profileDelta (a:ℝ) : ℝ := 3*profileR a-a*profileU a
noncomputable def profileK (a:ℝ) : ℝ := a*profileR a/4

theorem profileR_pos {a:ℝ} (ha:0<a) : 0<profileR a := by
  unfold profileR profileCum
  apply div_pos _ ha
  have h : exp (-2+a*1)>exp (-2) := exp_lt_exp.mpr (by linarith)
  linarith

theorem profile_moment_relation {a:ℝ} (ha:IsRoot a) : a*profileU a=profileR a := by
  have hap : 0<a := by linarith [ha.1]
  have he : exp (a-2)=exp a*exp (-2) := by rw [sub_eq_add_neg, exp_add]
  have he' : exp (-2+a*1)=exp a*exp (-2) := by rw [mul_one, add_comm, exp_add]
  unfold profileU profileR profileCum
  rw [he,he']
  field_simp
  nlinarith [ha.2.2]

theorem profileDelta_eq {a:ℝ} (ha:IsRoot a) : profileDelta a=2*profileR a := by
  unfold profileDelta
  rw [profile_moment_relation ha]
  ring

theorem profileDelta_pos {a:ℝ} (ha:IsRoot a) : 0<profileDelta a := by
  rw [profileDelta_eq ha]
  have := profileR_pos (show 0<a by linarith [ha.1])
  positivity

theorem profileK_nonneg {a:ℝ} (ha:IsRoot a) : 0≤profileK a := by
  unfold profileK
  have : 0<a := by linarith [ha.1]
  have := profileR_pos this
  positivity

theorem profile_ratio {a:ℝ} (ha:IsRoot a) : profileK a/(profileDelta a)^2=sharpConstant a := by
  have hap : 0<a := by linarith [ha.1]
  have hR := profileR_pos hap
  have hex : 1<exp a := by simpa using exp_lt_exp.mpr hap
  have h2 : exp (-2) ≠ 0 := (exp_pos _).ne'
  have hRform : profileR a = exp (-2)*(exp a-1)/a := by
    unfold profileR profileCum
    rw [mul_one, exp_add]
    ring
  rw [profileDelta_eq ha]
  unfold profileK sharpConstant
  rw [hRform]
  have hmul : exp 2 * exp (-2) = 1 := by rw [← exp_add]; norm_num
  field_simp
  nlinarith

end ErdosSarkozySharp
