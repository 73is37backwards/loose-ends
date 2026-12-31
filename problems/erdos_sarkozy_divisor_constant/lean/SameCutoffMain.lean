module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellFinalGate
public import problems.erdos_sarkozy_divisor_constant.lean.ShellReal
public import problems.erdos_sarkozy_divisor_constant.lean.ShellStrong
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- The same-cutoff conjecture from Part III, pp. 406–407, restated as
Problem 10 in the 1993 survey. This has no power dilation of the cutoff. -/
theorem erdos_sarkozy_partIII_problem10 {ε ω:ℝ} (hε:0<ε) (hω:0<ω) :
    ∀ᶠ x:ℝ in atTop,∀ A:Set ℕ,
      (log (log x))^(1+ε)<H A ⌊x⌋₊→ω*H A ⌊x⌋₊<(D A ⌊x⌋₊:ℝ) := by
  obtain ⟨B,s₀,hs₀,hbound⟩:=shell_log_bound_unconditional (K:=2) (by norm_num)
  exact same_cutoff_original_real hε (same_cutoff_original_of_log_bound hs₀ hbound hε hω)

/-- A stronger sufficient same-cutoff threshold, approaching linear in
log log x. Optimality of the threshold is not asserted. -/
theorem erdos_sarkozy_partIII_stronger {a ω:ℝ} (ha:2<a) (hω:0<ω) :
    ∀ᶠ x:ℝ in atTop,∀ A:Set ℕ,
      log (log x)*exp (a*sqrt (log (log (log x))))<H A ⌊x⌋₊→ω*H A ⌊x⌋₊<(D A ⌊x⌋₊:ℝ) := by
  have ha0:0<a:=by linarith
  have ha2:4<a^2:=by nlinarith [mul_pos (show 0<a-2 by linarith) (show 0<a+2 by linarith)]
  let K:=(1+a^2/4)/2
  have hK:1<K:=by dsimp [K];linarith
  have hK0:0<K:=by linarith
  have haK:4*K<a^2:=by dsimp [K];linarith
  obtain ⟨B,s₀,hs₀,hbound⟩:=shell_log_bound_unconditional hK
  exact same_cutoff_stronger_real ha0 (same_cutoff_stronger_of_log_bound hK0 hs₀ hbound ha0 haK hω)

#print axioms erdos_sarkozy_partIII_problem10
#print axioms erdos_sarkozy_partIII_stronger
end ErdosSarkozySharp
