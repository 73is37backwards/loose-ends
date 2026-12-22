module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeBits
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.ActivationCore
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section
open MeasureTheory ProbabilityTheory Set ErdosHall
open scoped ENNReal BigOperators Classical
namespace Occupancy
noncomputable section

/-- Prime presence in a finite exponent vector. -/
def selectedExp {P:Finset ℕ} (v:P→ℕ) : Finset P :=
  Finset.univ.filter (fun i=>0<v i)

theorem local_present_real (p : ℕ) (hp : 2≤p) :
    (geometricMeasure (primeParam p hp)).real {n:ℕ | 0<n} = 1/(p:ℝ) := by
  have E : {n:ℕ|0<n}=({0}:Set ℕ)ᶜ := by ext n; simp; omega
  rw [E,measureReal_compl (measurableSet_singleton _),geometric_singleton_real]
  simp

theorem finite_geometric_mask_mass (P : Finset ℕ) (hp : ∀ i : ↥P, (2 : ℕ) ≤ i.val) (A:Finset P) :
    (geometricPrimeModel (fun i:P=>i.val) hp).real {v | selectedExp v=A} =
      ∏ i:P, if i∈A then (1:ℝ)/i.val else 1-(1:ℝ)/i.val := by
  classical
  let T (i:P) : Set ℕ := if i∈A then {n | 0<n} else {0}
  have E : {v:P→ℕ | selectedExp v=A} = Set.univ.pi T := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro he i
      have hh : i∈selectedExp v ↔ i∈A := by rw [he]
      simp only [selectedExp,Finset.mem_filter,Finset.mem_univ,true_and] at hh
      by_cases hi:i∈A
      · simp [T,hi,hh.mpr hi]
      · have hz : v i = 0 := by
          by_contra hn
          exact hi (hh.mp (by omega))
        simp [T,hi,hz]
    · intro hv
      ext i
      specialize hv i
      by_cases hi:i∈A
      · simpa [T,hi,selectedExp] using hv
      · simpa [T,hi,selectedExp] using hv
  rw [E,measureReal_def,geometricPrimeModel]
  rw [show (Set.univ : Set P) = (Finset.univ : Finset P) by simp]
  rw [Measure.infinitePi_pi _ (fun _ _=>MeasurableSet.of_discrete),ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi:i∈A
  · simpa [T,hi,←measureReal_def] using local_present_real i.val (hp i)
  · simpa [T,hi,←measureReal_def] using geometric_singleton_real i.val (hp i) 0

local instance maskMeasurableSpace (P : Finset ℕ) : MeasurableSpace (Finset P) := ⊤
local instance maskMeasurableSingleton (P : Finset ℕ) : MeasurableSingletonClass (Finset P) := ⟨fun _=>trivial⟩

/-- The mask distributions of finite geometric valuations and the uniform
finite prime-bit model coincide (not just individual coordinate marginals). -/
theorem finite_selection_law (P:Finset ℕ) (hp:∀ i : ↥P, (2 : ℕ) ≤ i.val) :
    (geometricPrimeModel (fun i:P=>i.val) hp).map selectedExp =
      (Measure.uniformOfFinset (Finset.univ : Finset (PrimeBits P))).map selectedIndices := by
  classical
  let : ∀ i:P,Nonempty (Fin i.val) := fun i=>⟨⟨0,by have := hp i; omega⟩⟩
  let : Nonempty (PrimeBits P) := ⟨fun i=>⟨0,by have := hp i;omega⟩⟩
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (PrimeBits P))) := by
    constructor
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ,Finset.filter_true]
    have hcard : (Finset.univ : Finset (PrimeBits P)).card ≠ 0 := by
      exact Finset.card_ne_zero.mpr Finset.univ_nonempty
    exact ENNReal.div_self (by exact_mod_cast hcard) (ENNReal.natCast_ne_top _)
  have hf : Measurable (selectedExp : (P→ℕ)→Finset P) := measurable_of_countable _
  have hg : Measurable (selectedIndices : PrimeBits P→Finset P) := measurable_of_countable _
  apply Measure.ext_of_singleton
  intro A
  rw [←ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [Measure.map_apply hf (measurableSet_singleton A),Measure.map_apply hg (measurableSet_singleton A)]
  change (geometricPrimeModel (fun i:P=>i.val) hp).real {v|selectedExp v=A} =
    (Measure.uniformOfFinset (Finset.univ : Finset (PrimeBits P))).real {ω|selectedIndices ω=A}
  rw [finite_geometric_mask_mass]
  rw [measureReal_def,Measure.uniformOfFinset_apply,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  rw [← selected_subset_probability P (fun i=>by have :=hp i; omega) A]
  simp [eventProb]

theorem finite_mask_event (P:Finset ℕ) (hp:∀ i : ↥P, (2 : ℕ) ≤ i.val) (E:Set (Finset P)) :
    (geometricPrimeModel (fun i:P=>i.val) hp).real {v|selectedExp v∈E} =
      eventProb (Finset.univ.filter (fun ω:PrimeBits P=>selectedIndices ω∈E)) := by
  classical
  have hf : Measurable (selectedExp : (P→ℕ)→Finset P) := measurable_of_countable _
  have hg : Measurable (selectedIndices : PrimeBits P→Finset P) := measurable_of_countable _
  have he : MeasurableSet E := trivial
  have H := congrArg (fun M : Measure (Finset P)=>M.real E) (finite_selection_law P hp)
  rw [measureReal_def,measureReal_def,Measure.map_apply hf he,Measure.map_apply hg he] at H
  rw [Measure.uniformOfFinset_apply,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast] at H
  change (geometricPrimeModel (fun i:P=>i.val) hp).real (selectedExp ⁻¹' E) = _
  simpa [eventProb,measureReal_def] using H

#print axioms finite_geometric_mask_mass
#print axioms finite_selection_law
#print axioms finite_mask_event
end
end Occupancy
