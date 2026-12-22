module

public import problems.erdos_hall_separable_density.lean.Density
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Finset Filter
open scoped Topology
namespace ErdosHall
noncomputable section

/-- The positive integers satisfying A and at most the real cutoff x. -/
def realPrefixSet (A : Set ℕ) (x : ℝ) : Finset ℕ := prefixSet A ⌊x⌋₊

def realPrefixCount (A : Set ℕ) (x : ℝ) : ℕ := (realPrefixSet A x).card

/-- This finite set has exactly the literal real-cutoff membership condition. -/
theorem mem_realPrefixSet {A : Set ℕ} {x : ℝ} {n : ℕ} :
    n∈realPrefixSet A x ↔ 0<n ∧ (n:ℝ)≤x ∧ n∈A := by
  classical
  unfold realPrefixSet prefixSet
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hpos,hfloor⟩,hA⟩
    exact ⟨by omega,(Nat.le_floor_iff' (by omega : n≠0)).mp hfloor,hA⟩
  · rintro ⟨hpos,hx,hA⟩
    exact ⟨⟨by omega,(Nat.le_floor_iff' (ne_of_gt hpos)).mpr hx⟩,hA⟩

/-- Natural density at integer cutoffs is equivalent to the real-cutoff
limit needed in the manuscript. This strengthens the requested zero case
to an arbitrary limiting density. -/
theorem hasDensity_realCutoff {A : Set ℕ} {d : ℝ} (h : HasDensity A d) :
    Tendsto (fun x : ℝ => (realPrefixCount A x:ℝ)/x) atTop (𝓝 d) := by
  have hfloor : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hi : Tendsto (fun x : ℝ => densityAt A ⌊x⌋₊) atTop (𝓝 d) := h.comp hfloor
  have hr : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)/x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have H := hi.mul hr
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hpos : (0:ℝ)<x := by linarith
  have hf : 0<⌊x⌋₊ := by
    have H : 1≤⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0≤x)).mpr (by simpa using hx)
    exact H
  have hfr : (0:ℝ)<⌊x⌋₊ := by exact_mod_cast hf
  change ((prefixCount A ⌊x⌋₊:ℝ)/(⌊x⌋₊:ℝ))*((⌊x⌋₊:ℝ)/x)=(prefixCount A ⌊x⌋₊:ℝ)/x
  field_simp

#print axioms mem_realPrefixSet
#print axioms hasDensity_realCutoff
end
end ErdosHall

