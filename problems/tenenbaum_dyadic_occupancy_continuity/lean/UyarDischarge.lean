module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.UyarPort
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.UyarRatio

@[expose] public section

open Finset Filter
open scoped Topology
namespace Occupancy
noncomputable section

/-- Literal equality of the ported ratio and the ratio already used in
the occupancy transfer. Neither changes the treatment of dyadic endpoints. -/
theorem uyar_port_ratio_exact (n : ℕ) :
    Uyar.ratio n = upperDyadicRatio n := by
  rw [uyar_ratio_exact]
  rfl

theorem uyar_port_scale_exact (j : ℕ) :
    Uyar.scaleStart j = scaleStart j := rfl

theorem uyar_port_phase_exact (y n : ℕ) :
    Uyar.phaseMean (Uyar.smoothPart (Nat.primesLE y) n) =
      uyarPhaseMean (smoothAt y n) := rfl

/-- The imported collision estimate counts exactly the same positive
integer arguments as the internal transfer. -/
theorem uyarCollision_proved : UyarCollision Uyar.splitAverage := by
  intro η δ hη hδ
  simpa only [uyar_port_ratio_exact,uyar_port_scale_exact] using
    (Uyar.all_collision_count hη hδ)

/-- The ported natural-density mixing estimate counts all n < X.
Multiplication by X at positive X recovers exactly the raw count. -/
theorem uyarMixing_proved : UyarMixing Uyar.splitAverage := by
  classical
  intro y η δ hη hδ
  filter_upwards [Uyar.splitAverage_mixing y hη hδ,
    eventually_gt_atTop (0:ℕ)] with X hX hp
  let S : Set ℕ := {n | η < |Uyar.splitAverage y n - uyarPhaseMean (smoothAt y n)|}
  let T : Finset ℕ := (range X).filter (fun n => n ∈ S)
  have he : S ∩ Set.Iio X = (T : Set ℕ) := by
    ext n
    simp [T,and_comm]
  have hfreq : Uyar.freq S X = (T.card : ℝ) / X := by
    simp only [Uyar.freq,Set.partialDensity,Set.inter_univ,Set.univ_inter,
      he,Set.ncard_coe_finset,Set.ncard_Iio_nat]
  have hr : Uyar.freq S X ≤ δ := by
    simpa only [uyar_port_phase_exact,S] using hX
  rw [hfreq] at hr
  have hp' : (0:ℝ) < X := by exact_mod_cast hp
  change (T.card:ℝ) ≤ X*δ
  exact (le_trans ((div_le_iff₀ hp').mp hr) (le_of_eq (mul_comm δ (X:ℝ))))

end
end Occupancy
