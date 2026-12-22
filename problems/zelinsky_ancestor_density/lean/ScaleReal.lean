module

public import problems.zelinsky_ancestor_density.lean.ScaleNat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Real Filter
open scoped Topology
namespace ZelinskyAncestor
noncomputable def scaleT (l:ℝ) : ℕ := iterSqrt 4 ⌊l/2⌋₊

theorem scaleT_bounds {l:ℝ} (hl:0≤l) (ht:1≤scaleT l) :
    2*(scaleT l:ℝ)^16≤l ∧ l≤131072*(scaleT l:ℝ)^16 := by
  have H := iterSqrt_bounds 4 ⌊l/2⌋₊
  change (scaleT l)^16≤⌊l/2⌋₊ ∧ ⌊l/2⌋₊ < (scaleT l+1)^16 at H
  have h1 : (scaleT l:ℝ)^16≤l/2 := by
    exact_mod_cast (Nat.le_floor_iff (by linarith : 0≤l/2)).mp H.1
  have h2 := (Nat.floor_lt (show 0≤l/2 by linarith)).mp H.2
  push_cast at h2
  have htR : (1:ℝ)≤scaleT l := by exact_mod_cast ht
  have hpow : ((scaleT l:ℝ)+1)^16≤(2*(scaleT l:ℝ))^16 := by gcongr; linarith
  constructor
  · linarith
  · rw [mul_pow] at hpow
    norm_num at hpow
    linarith

theorem scaleT_tendsto : Tendsto scaleT atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨2*(N:ℝ)^16,?_⟩
  intro l hl
  have hN : N^16≤⌊l/2⌋₊ := (Nat.le_floor_iff (by linarith [show 0≤(N:ℝ)^16 by positivity])).2 (by push_cast;linarith)
  have H := (iterSqrt_bounds 4 ⌊l/2⌋₊).2
  change ⌊l/2⌋₊ < (scaleT l+1)^16 at H
  have hh : N^16 < (scaleT l+1)^16 := hN.trans_lt H
  have hlt : N < scaleT l+1 := (Nat.pow_lt_pow_iff_left (by decide : 16≠0)).mp hh
  omega
end ZelinskyAncestor
