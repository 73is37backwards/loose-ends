module
public import problems.erdos_sarkozy_divisor_constant.lean.PointwiseConsequences
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

/-- Every smaller first-order constant fails at every sufficiently large
integer cutoff; these are also real-cutoff counterexamples. -/
theorem partIV_problem1_necessary_from_upper (h:PointwiseUpper 1) :
    ∀ Ω:ℝ,0<Ω→∀ ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,∃ A:Set ℕ,A⊆↑(Icc 1 n) ∧
      (2*sqrt Ω-ε)*sqrt (ell n)<log (H A n) ∧
      (D A (n^2):ℝ)<(log (n:ℝ))^Ω := by
  intro Ω hΩ ε hε
  have hs : 0<sqrt Ω := sqrt_pos.2 hΩ
  have hmax : max 0 (sqrt Ω-ε/2)<sqrt Ω := max_lt hs (by linarith)
  obtain ⟨κ,hκlo,hκhi⟩:=exists_between hmax
  have hκ : 0<κ := (le_max_left _ _).trans_lt hκlo
  have hκ' : sqrt Ω-ε/2<κ := (le_max_right _ _).trans_lt hκlo
  have hgap1 : 0<2*κ-(2*sqrt Ω-ε) := by linarith
  have hgap2 : 0<Ω-κ^2 := by
    have H := pow_lt_pow_left₀ hκhi hκ.le (by norm_num : (2:ℕ)≠0)
    rw [sq_sqrt hΩ.le] at H
    linarith
  let η:=min (2*κ-(2*sqrt Ω-ε)) (Ω-κ^2)/2
  have hη : 0<η := by dsimp [η]; positivity
  have hη1 : η<2*κ-(2*sqrt Ω-ε) := by
    have H := min_le_left (2*κ-(2*sqrt Ω-ε)) (Ω-κ^2)
    dsimp [η]
    linarith
  have hη2 : η<Ω-κ^2 := by
    have H := min_le_right (2*κ-(2*sqrt Ω-ε)) (Ω-κ^2)
    dsimp [η]
    linarith
  filter_upwards [h κ hκ η hη,ell_top.eventually_gt_atTop 0,eventually_ge_atTop (2:ℕ)] with n hN hL hn
  obtain ⟨A,hsub,hH,hD⟩:=hN
  have hsL : 0<sqrt (ell n) := sqrt_pos.2 hL
  have hratio : 2*κ-η<log (H A n)/sqrt (ell n) := by
    have H := (abs_lt.mp hH).1
    linarith
  have hmass : (2*sqrt Ω-ε)*sqrt (ell n)<log (H A n) := by
    have H := (lt_div_iff₀ hsL).mp hratio
    have J := mul_lt_mul_of_pos_right (show 2*sqrt Ω-ε<2*κ-η by linarith) hsL
    exact J.trans H
  have hlogD : log (D A (n^2):ℝ)<Ω*ell n := by
    rw [dilate_one] at hD
    have H := (div_le_iff₀ hL).mp hD
    exact H.trans_lt (mul_lt_mul_of_pos_right (by linarith : κ^2+η<Ω) hL)
  have hln : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  refine ⟨A,hsub,hmass,?_⟩
  by_cases hz:D A (n^2)=0
  · simp [hz,Real.rpow_pos_of_pos hln]
  · have hpos : 0<(D A (n^2):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [←Real.exp_log hpos,Real.rpow_def_of_pos hln]
    apply exp_lt_exp.mpr
    unfold ell at hlogD
    simpa [mul_comm] using hlogD

#print axioms partIV_problem1_necessary_from_upper
end ErdosSarkozySharp
