module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerPositive
public import problems.erdos_sarkozy_divisor_constant.lean.LowerSparse
public import problems.erdos_sarkozy_divisor_constant.lean.LowerSlow
public import problems.erdos_sarkozy_divisor_constant.lean.Scalar
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

theorem sharpConstant_lt_one {a:ℝ} (ha:IsRoot a) : sharpConstant a<1 := by
  have ha0 : 0<a := by linarith [ha.1]
  have hE : a≤exp a-1 := by linarith [Real.add_one_le_exp a]
  have h2 : exp 2<8 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,exp_pos 1]
  unfold sharpConstant
  apply (div_lt_iff₀ (show 0<16*(exp a-1) by linarith)).mpr
  rw [one_mul]
  have H := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos ha0)
  have J : a^2*8<16*a := by nlinarith [mul_pos ha0 (sub_pos.mpr ha.2.1)]
  linarith

/-- The limsup reduction, with both analytic lower gates explicitly supplied.
The gates are proved separately by the finite amplifier and weighted sums. -/
theorem universal_lower_from_gates {a:ℝ} (ha:IsRoot a) (A:Set ℕ)
    (hA:Tendsto (H A) atTop atTop)
    (hpositive:∀ s>0,∀ g>0,∀ τ>s*g+lowerF a s,
      ∀ᶠ n in atTop,τ*ell n<log (H A (lowerCut (a/2) n))→g*(ell n)^2≤log (D A n:ℝ))
    (hsparse:∃ c>0,∀ᶠ n in atTop,∀ h:ℝ,a/2/4*sqrt (ell n)<h→h/ell n<a/2/4→
      h≤log (H A (lowerCut (a/2) n))→ c*h*ell n/log (2*ell n/h)≤log (D A n:ℝ))
    {b:ℝ} (hb:b<sharpConstant a) : ∃ᶠ n in atTop,b<score A n := by
  let b' := (max 0 b+sharpConstant a)/2
  have hc := sharpConstant_pos ha
  have hb' : b'<sharpConstant a := by dsimp [b']; have := max_lt hc hb; linarith
  have hb'0 : 0<b' := by dsimp [b']; linarith [le_max_left 0 b]
  have hbb' : b<b' := by dsimp [b']; linarith [le_max_right 0 b,max_lt hc hb]
  suffices H : ∃ᶠ n in atTop,b'<score A n from H.mono (fun _ H=>hbb'.trans H)
  have hθ : 0<a/2 := by linarith [ha.1]
  have hθ1 : a/2<1 := by linarith [ha.2.1]
  obtain ⟨δ,hδ,_,hup,hlow⟩ := densityRatio_records hA
  rcases hδ.eq_or_lt with h|h
  · subst δ
    by_cases hlarge:∃ᶠ n in atTop,sqrt (ell n)<log (H A n)
    · obtain ⟨c,hc,hgate⟩ := hsparse
      exact sparse_records_lower hA hθ hθ1 hc hb'0 (by simpa using hup) hlarge hgate
    · have hslow : ∀ᶠ n in atTop,log (H A n)≤sqrt (ell n) := by simpa only [not_frequently,not_lt] using hlarge
      exact very_slow_lower hA hslow hb'0 (hb'.trans (sharpConstant_lt_one ha))
  · obtain ⟨s,hs,g,hg,hmargin,hτ⟩ := lower_variational ha h hb'
    let τ := (s*g+lowerF a s+(a/2)*δ)/2
    have hτ0 : 0<τ := by dsimp [τ]; nlinarith [lowerF_pos ha hs,mul_pos hs hg,mul_pos hθ h]
    have hτ1 : τ<(a/2)*δ := by dsimp [τ]; linarith
    have hτ2 : s*g+lowerF a s<τ := by dsimp [τ]; linarith
    exact positive_records_lower hA hθ hθ1 h hb'0 hmargin hτ0 hτ1 hup hlow (hpositive s hs g hg τ hτ2)

#print axioms sharpConstant_lt_one
#print axioms universal_lower_from_gates
end ErdosSarkozySharp
