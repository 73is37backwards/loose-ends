module
public import problems.tenenbaum_occupancy_linear_upper.lean.PowerfulCore
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators Topology
namespace Occupancy
noncomputable section


def powerPrimeModel (P:Finset ℕ) (hp:∀ i : ↥P, (2:ℕ) ≤ i.val) : Measure (P→PowerMark) :=
  Measure.infinitePi (fun i=>powerfulMarkMeasure i.val (hp i))

def powerGeom (P:Finset ℕ) (hp:∀ i : ↥P, (2:ℕ) ≤ i.val) : Measure (P→ℕ) :=
  geometricPrimeModel (fun i:P=>i.val) hp

def powerThin (P:Finset ℕ) : Measure (P→Bool) := Measure.pi (fun i:P=>thinMeasure i.val)

instance (P:Finset ℕ) (hp:∀ i : ↥P, (2:ℕ) ≤ i.val) : IsProbabilityMeasure (powerPrimeModel P hp) := by
  unfold powerPrimeModel; infer_instance

instance (P:Finset ℕ) (hp:∀ i : ↥P, (2:ℕ) ≤ i.val) : IsProbabilityMeasure (powerGeom P hp) := by
  unfold powerGeom; infer_instance

instance (P:Finset ℕ) : IsProbabilityMeasure (powerThin P) := by
  unfold powerThin; infer_instance

theorem finite_power_exponent_law (P:Finset ℕ) (hp:∀ i : ↥P, (2:ℕ) ≤ i.val) :
    (powerPrimeModel P hp).map (fun ω i=>markedExponent (ω i)) = powerGeom P hp := by
  unfold powerPrimeModel powerGeom geometricPrimeModel
  rw [Measure.infinitePi_map_pi _ (fun _=>measurable_of_countable markedExponent)]
  congr 1
  funext i
  exact local_powerful_mark_law _ _

def regroupPower (P:Finset ℕ) (ω:P→PowerMark) :
    (P→ℕ) × ((P→ℕ) × (P→Bool)) :=
  (fun i=>(ω i).1, (fun i=>(ω i).2.1,fun i=>(ω i).2.2))

theorem regroup_power_law (P:Finset ℕ) (hp:∀ i : ↥P, (2:ℕ) ≤ i.val) :
    (powerPrimeModel P hp).map (regroupPower P) =
      (powerGeom P hp).prod ((powerGeom P hp).prod (powerThin P)) := by
  let μ : P→Measure ℕ := fun i=>geometricMeasure (primeParam i.val (hp i))
  let ν : P→Measure Bool := fun i=>thinMeasure i.val
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow ℕ (ℕ×Bool) P
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow ℕ Bool P
  have H1 := (measurePreserving_arrowProdEquivProdArrow ℕ (ℕ×Bool) P μ (fun i=>(μ i).prod (ν i))).map_eq
  have H2 := (measurePreserving_arrowProdEquivProdArrow ℕ Bool P μ ν).map_eq
  change (Measure.pi (fun i=> (μ i).prod ((μ i).prod (ν i)))).map e1 =
    (Measure.pi μ).prod (Measure.pi (fun i=>(μ i).prod (ν i))) at H1
  change (Measure.pi (fun i=>(μ i).prod (ν i))).map e2=(Measure.pi μ).prod (Measure.pi ν) at H2
  unfold powerPrimeModel powerGeom geometricPrimeModel powerThin
  rw [Measure.infinitePi_eq_pi,Measure.infinitePi_eq_pi]
  change (Measure.pi (fun i=>(μ i).prod ((μ i).prod (ν i)))).map (regroupPower P) = _
  have HE : regroupPower P = (Prod.map id e2) ∘ e1 := rfl
  rw [HE,←Measure.map_map (measurable_of_countable _) e1.measurable,H1,
      ←Measure.map_prod_map _ _ measurable_id e2.measurable, Measure.map_id,H2]

#print axioms finite_power_exponent_law
#print axioms regroup_power_law

#print axioms powerTau_mean_le

#print axioms local_powerful_mark_law
end
end Occupancy

