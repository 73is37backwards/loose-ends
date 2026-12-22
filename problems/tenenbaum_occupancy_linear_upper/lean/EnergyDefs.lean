module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Tactic

@[expose] public section
open Finset MeasureTheory Set
open scoped BigOperators
namespace OccupancyLinearUpper
noncomputable section

def tri (t:ℝ) : ℝ := max 0 (1-|t|)

def signedLog {ι:Type*} [Fintype ι] (a:ι→ℝ) (σ:ι→Fin 3) : ℝ :=
  ∑ i, ((σ i).val-1:ℝ)*a i

def signWeight {ι:Type*} [Fintype ι] (σ:ι→Fin 3) : ℝ :=
  ∏ i, if σ i=1 then 1 else (1/2:ℝ)

def signedCorr {ι:Type*} [Fintype ι] [DecidableEq ι] (a:ι→ℝ) (u:ℝ) : ℝ :=
  ∑ σ:ι→Fin 3, signWeight σ * tri (u+signedLog a σ)

def squareEnergy (P:Finset ℕ) : ℝ :=
  signedCorr (fun p:↑P=>Real.logb 2 p.val) 0

def corr {ι:Type*} [Fintype ι] (a:ι→ℝ) (u:ℝ) : ℝ :=
  (∑ i,∑ j,tri (u+a j-a i))/(Fintype.card ι:ℝ)

def energy {ι:Type*} [Fintype ι] (a:ι→ℝ) : ℝ := corr a 0

theorem tri_nonneg (t:ℝ) : 0≤tri t := le_max_left _ _
theorem tri_le_one (t:ℝ) : tri t≤1 := max_le (by norm_num) (by linarith [abs_nonneg t])
theorem tri_zero_of_one_le_abs (t:ℝ) (h:1≤|t|) : tri t=0 := max_eq_left (by linarith)

theorem signWeight_nonneg {ι:Type*} [Fintype ι] (σ:ι→Fin 3) : 0≤signWeight σ := by
  unfold signWeight
  exact prod_nonneg (fun i _=>by split <;> norm_num)

theorem signedCorr_nonneg {ι:Type*} [Fintype ι] [DecidableEq ι] (a:ι→ℝ) (u:ℝ) : 0≤signedCorr a u := by
  unfold signedCorr
  exact sum_nonneg (fun σ _=>mul_nonneg (signWeight_nonneg σ) (tri_nonneg _))

end
end OccupancyLinearUpper

