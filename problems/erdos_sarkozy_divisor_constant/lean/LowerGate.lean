module
public import problems.erdos_sarkozy_divisor_constant.lean.LowMass
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
public import problems.erdos_sarkozy_divisor_constant.lean.Scalar
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

/-- Turn the exact finite amplifier and weighted Euler-product estimates
into the positive-density record gate. -/
theorem positive_gate_of_euler {a s g τ:ℝ} (ha:IsRoot a) (hs:0<s) (hg:0<g)
    (hτ:s*g+lowerF a s<τ) (A:Set ℕ) (P:ℕ→Finset ℕ) (w:ℕ→ℕ→ℝ)
    (hamp:∀ᶠ n in atTop,
      (∀ p∈P n,Nat.Prime p) ∧ (∀p∈P n,0≤w n p ∧ w n p≤1) ∧
      1<n ∧ 1≤lowerCut (a/2) n ∧ (lowerCut (a/2) n)^8≤n ∧
      ∑p∈P n,log (p:ℝ)*w n p≤log (n:ℝ)/8)
    (heuler:∀ ε>0,∀ᶠ n in atTop,
      (∏p∈(lowerCut (a/2) n).primesLE,(1+exp (-(s/ell n)*ampLog (P n) (w n) p)/((p:ℝ)-1)))≤
        exp ((lowerF a s+ε)*ell n)) :
    ∀ᶠ n in atTop,τ*ell n<log (H A (lowerCut (a/2) n))→g*(ell n)^2≤log (D A n:ℝ) := by
  let ε := (τ-(s*g+lowerF a s))/2
  have he : 0<ε := by dsimp [ε]; linarith
  have hτ0 : 0<τ := by nlinarith [mul_pos hs hg,lowerF_pos ha hs]
  filter_upwards [hamp,heuler ε he,ell_top.eventually_gt_atTop 0,
    ell_top.eventually_gt_atTop (log 2/ε),ell_top.eventually_gt_atTop (log 8/τ)] with n haN heN hl hl2 hl8
  intro hH
  obtain ⟨hP,hw,hx,hy0,hy,hme⟩ := haN
  let y := lowerCut (a/2) n
  have hH0 : 0< H A y := by
    have H0 := H_nonneg A y
    by_contra! h
    have J : H A y=0 := by linarith
    change τ*ell n<log (H A y) at hH
    rw [J,log_zero] at hH
    nlinarith
  have hL : lowMass y (ampLog (P n) (w n)) (g*(ell n)^2)≤H A y/2 := by
    have H1 := lowMass_bound y (ampLog (P n) (w n)) (s:=s/ell n) (T:=g*(ell n)^2) (by positivity)
    have H2 := H1.trans (mul_le_mul_of_nonneg_left heN (exp_pos _).le)
    rw [←Real.exp_add] at H2
    have hh := (div_lt_iff₀ he).mp hl2
    have H3 : s/ell n*(g*ell n^2)+(lowerF a s+ε)*ell n≤log (H A y)-log 2 := by
      rw [show s/ell n*(g*ell n^2)=s*g*ell n by field_simp [hl.ne']]
      dsimp [ε] at hh ⊢
      nlinarith
    have H4 := Real.exp_le_exp.mpr H3
    rw [Real.exp_sub,Real.exp_log hH0,Real.exp_log (by norm_num:(0:ℝ)<2)] at H4
    exact H2.trans H4
  have HD := high_mass_divisor (A:=A) (P n) (w n) hP hw hx hy0 hy hme hL
  have HH : 8≤H A y := by
    have J := (div_lt_iff₀ hτ0).mp hl8
    calc
      (8:ℝ)=exp (log 8) := (Real.exp_log (by norm_num)).symm
      _≤exp (log (H A y)) := Real.exp_le_exp.mpr (by linarith)
      _=H A y := Real.exp_log hH0
  have HD' : exp (g*ell n^2)≤(D A n:ℝ) := by
    have H1 := mul_le_mul_of_nonneg_left (show 1≤H A y/8 by linarith) (exp_pos (g*ell n^2)).le
    rw [mul_one,←mul_div_assoc] at H1
    exact H1.trans HD
  have H := Real.log_le_log (exp_pos _) HD'
  rwa [Real.log_exp] at H

#print axioms positive_gate_of_euler
end ErdosSarkozySharp
