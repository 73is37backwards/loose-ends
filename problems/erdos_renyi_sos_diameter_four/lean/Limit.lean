module
public import problems.erdos_renyi_sos_diameter_four.lean.Upper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

namespace ERSDiameterFour

open Filter
open scoped Topology

/-- The minimum is attained for every k ≥ 8, since the explicit upper graph exists. -/
theorem F4_attained (k : ℕ) (hk : 8 ≤ k) : F4 k ∈ edgeCounts k := by
  have hn : (edgeCounts k).Nonempty := ⟨_,upper_graph_exists k hk⟩
  exact csInf_mem hn

/-- Upper estimate of the original paper, proved from the explicit graph. -/
theorem F4_upper (k : ℕ) (hk : 8 ≤ k) : F4 k ≤ k^2+k+3 := by
  exact csInf_le' (upper_graph_exists k hk)

/-- A sharp edge-count lower estimate implies the literal asymptotic via squeezing.
The lower estimate is established in the adjoining core module. -/
theorem F4_limit_of_lower
    (hLower : ∀ k : ℕ, 60 ≤ k → (k:ℝ) ≤ (F4 k : ℝ) - (k:ℝ)^2 + 500*(k:ℝ)^(2/3:ℝ)) :
    Tendsto (fun k : ℕ => ((F4 k : ℝ) - (k:ℝ)^2)/(k:ℝ)) atTop (𝓝 1) := by
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hL : Tendsto (fun k : ℕ => 1 - 500*(k:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ => (k:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero, sub_zero] using hc.sub (h.const_mul (500:ℝ))
  have hU : Tendsto (fun k : ℕ => 1 + 3/(k:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using hc.add (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop (60:ℕ)] with k hk
    have hkpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have hp : (k:ℝ)^(-(1/3):ℝ) = (k:ℝ)^(2/3:ℝ)/(k:ℝ) := by
      rw [← Real.rpow_sub_one hkpos.ne']
      congr 1
      norm_num
    rw [hp, le_div_iff₀ hkpos]
    have he : (1-500*((k:ℝ)^(2/3:ℝ)/(k:ℝ)))*(k:ℝ) = (k:ℝ)-500*(k:ℝ)^(2/3:ℝ) := by
      field_simp [hkpos.ne']
    rw [he]
    linarith [hLower k hk]
  · filter_upwards [eventually_ge_atTop (8:ℕ)] with k hk
    have hkpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    rw [div_le_iff₀ hkpos]
    have he : (1+3/(k:ℝ))*(k:ℝ) = (k:ℝ)+3 := by field_simp [hkpos.ne']
    rw [he]
    have hu : (F4 k:ℝ) ≤ (k:ℝ)^2+(k:ℝ)+3 := by exact_mod_cast F4_upper k hk
    linarith

end ERSDiameterFour
