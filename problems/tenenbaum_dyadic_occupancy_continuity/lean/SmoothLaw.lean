module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Convention
public import problems.erdos_hall_separable_density.lean.Periodic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace Occupancy
noncomputable section

/-- Exact limiting frequency of each finite prime valuation vector, including
arbitrarily large (but fixed) exponents. -/
theorem valuation_pattern_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι→ℕ) (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    (k : ι→ℕ) :
    Tendsto (fun N:ℕ => (((Icc 1 N).filter
      (fun n=>∀ i,n.factorization (p i)=k i)).card:ℝ)/(N:ℝ))
      atTop (𝓝 (∏ i,(1-1/(p i:ℝ))/(p i:ℝ)^(k i))) := by
  classical
  let m : ι→ℕ:=fun i=>p i^(k i+1)
  have hm : ∀ i,0<m i:=fun i=>pow_pos (hp i).pos _
  have hc:=ErdosHall.prime_power_coprime p k hp hinj
  let E : Finset (∀ i,Fin (m i)) := Fintype.piFinset
      (fun i=>ErdosHall.exactEvent (p i) (k i) (k i))
  have he : ∀ n:ℕ,0<n → ((fun i=>ErdosHall.residue (m i) (hm i) n)∈E ↔
      ∀ i,n.factorization (p i)=k i) := by
    intro n hn
    rw [Fintype.mem_piFinset]
    apply forall_congr'
    intro i
    rw [←ErdosHall.truncVal_exactEvent (p i) (k i) (k i) (hp i) le_rfl]
    rw [ErdosHall.truncVal_residue (p i) (k i) n (hp i) hn.ne']
    omega
  have hC : ∀ N:ℕ,((Icc 1 N).filter (fun n=>(fun i=>ErdosHall.residue (m i) (hm i) n)∈E)).card =
      ((Icc 1 N).filter (fun n=>∀ i,n.factorization (p i)=k i)).card := by
    intro N
    congr 1
    ext n
    simp only [mem_filter,mem_Icc]
    exact and_congr_right (fun h=>he n (by omega))
  have hmass : (E.card:ℝ)/Fintype.card (∀ i,Fin (m i)) =
      ∏ i,(1-1/(p i:ℝ))/(p i:ℝ)^(k i) := by
    dsimp [E]
    rw [ErdosHall.piFinset_mass]
    exact Finset.prod_congr rfl fun i _=>
      ErdosHall.exactEvent_mass (p i) (k i) (k i) (hp i).pos le_rfl
  have H := ErdosHall.crt_periodic_density_raw m hm hc E
  simp_rw [hC,hmass] at H
  exact H

#print axioms valuation_pattern_density
end
end Occupancy
