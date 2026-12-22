module

public import problems.tenenbaum_occupancy_full_support.lean.LowerGeometry
public import problems.tenenbaum_occupancy_full_support.lean.Tail

@[expose] public section
open Occupancy MeasureTheory Filter Set
open scoped Topology
namespace OccupancySupport
noncomputable section

def coreWidth (m:ℕ) : ℝ := 1+Real.logb 2 m

theorem coreWidth_pos (m:ℕ) (hm:0<m) : 0<coreWidth m := by
  unfold coreWidth
  have H := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by exact_mod_cast hm : (1:ℝ)≤m)
  linarith

theorem occupancy_lower_wide_normalized (m r:ℕ) (hm:0<m) (hr:0<r) (hcp:m.Coprime r) :
    occupancy m * (2*wideOccupancy (2*coreWidth m) r-1)≤occupancy (m*r) := by
  have H := occupancy_lower_wide m r hm hr hcp
  have E : 2*wideOccupancy (2*coreWidth m) r =
      length (2*coreWidth m) (divisorCenters r)/(coreWidth m*(r.divisors.card:ℝ)) := by
    unfold wideOccupancy
    ring
  rw [E]
  exact H

theorem occupancy_limit_bounds (e:ℕ≃Nat.Primes) (H m:ℕ) (v:ℕ→ℕ)
    (hm:0<m) (hcore:cutoffModel e H v=m) :
    occupancy m*(2*wideTailLimit (2*coreWidth m) e H v-1) ≤ limitOccupancy e v ∧
      limitOccupancy e v ≤ occupancy m := by
  constructor
  · have hs : 0<2*coreWidth m := by have := coreWidth_pos m hm; positivity
    have hl := (tendsto_const_nhds (x:=occupancy m)).mul
      ((tendsto_const_nhds (x:=(2:ℝ))).mul (wideTail_tendsto (2*coreWidth m) hs e H v) |>.sub
        (tendsto_const_nhds (x:=(1:ℝ))))
    apply le_of_tendsto_of_tendsto hl (cutoffOccupancy_tendsto e v)
    filter_upwards [eventually_ge_atTop H] with y hy
    obtain ⟨he,hr,hc⟩:=cutoff_prefix_split e H y v hy
    rw [hcore] at he hc
    change occupancy m*(2*wideOccupancy (2*coreWidth m) (prefixRemainder e H y v)-1) ≤ occupancy (cutoffModel e y v)
    rw [he]
    exact occupancy_lower_wide_normalized m _ hm hr hc
  · have hb : BddBelow (Set.range (fun y:ℕ=>cutoffOccupancy e y v)) := ⟨0,fun _ ⟨y,hy⟩=>hy ▸ occupancy_nonneg _⟩
    have H' := ciInf_le hb H
    change limitOccupancy e v ≤ cutoffOccupancy e H v at H'
    simpa [cutoffOccupancy,hcore] using H'

#print axioms occupancy_limit_bounds
end
end OccupancySupport
