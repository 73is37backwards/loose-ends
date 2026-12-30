module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellStrong
@[expose] public section
namespace ErdosSarkozySharp
open Filter Real
open scoped Topology

theorem same_cutoff_original_real {ε ω:ℝ} (hε:0<ε)
    (h:∀ᶠ n:ℕ in atTop,∀ A:Set ℕ,(ell n)^(1+ε)<H A n→ω*H A n<(D A n:ℝ)) :
    ∀ᶠ x:ℝ in atTop,∀ A:Set ℕ, (log (log x))^(1+ε)<H A ⌊x⌋₊→ω*H A ⌊x⌋₊<(D A ⌊x⌋₊:ℝ) := by
  have hfloor:Tendsto (fun x:ℝ=>⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hn := hfloor.eventually (eventually_ge_atTop (3:ℕ))
  have hL := hfloor.eventually (ell_top.eventually_ge_atTop 1)
  filter_upwards [hfloor.eventually h,hn,hL,eventually_ge_atTop (3:ℝ)] with x hx hn hL hx3
  intro A hA
  have hnx:(⌊x⌋₊:ℝ)≤x:=Nat.floor_le (by linarith)
  have hn1:(1:ℝ)<⌊x⌋₊:=by exact_mod_cast (show 1<⌊x⌋₊ by omega)
  have hle:ell ⌊x⌋₊≤log (log x):=log_le_log (log_pos hn1) (log_le_log (by linarith) hnx)
  exact hx A ((rpow_le_rpow (by linarith) hle (by linarith : 0≤1+ε)).trans_lt hA)

theorem same_cutoff_stronger_real {a ω:ℝ} (ha:0<a)
    (h:∀ᶠ n:ℕ in atTop,∀ A:Set ℕ,ell n*exp (a*sqrt (log (ell n)))<H A n→ω*H A n<(D A n:ℝ)) :
    ∀ᶠ x:ℝ in atTop,∀ A:Set ℕ,
      log (log x)*exp (a*sqrt (log (log (log x))))<H A ⌊x⌋₊→ω*H A ⌊x⌋₊<(D A ⌊x⌋₊:ℝ) := by
  have hfloor:Tendsto (fun x:ℝ=>⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hn := hfloor.eventually (eventually_ge_atTop (3:ℕ))
  have hL := hfloor.eventually (ell_top.eventually_ge_atTop 1)
  filter_upwards [hfloor.eventually h,hn,hL,eventually_ge_atTop (3:ℝ)] with x hx hn hL hx3
  intro A hA
  have hnx:(⌊x⌋₊:ℝ)≤x:=Nat.floor_le (by linarith)
  have hn1:(1:ℝ)<⌊x⌋₊:=by exact_mod_cast (show 1<⌊x⌋₊ by omega)
  have hle:ell ⌊x⌋₊≤log (log x):=log_le_log (log_pos hn1) (log_le_log (by linarith) hnx)
  have he:exp (a*sqrt (log (ell ⌊x⌋₊)))≤exp (a*sqrt (log (log (log x)))):=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (log_le_log (by linarith) hle)) ha.le)
  exact hx A ((mul_le_mul hle he (exp_pos _).le (by linarith)).trans_lt hA)

#print axioms same_cutoff_original_real
#print axioms same_cutoff_stronger_real
end ErdosSarkozySharp
