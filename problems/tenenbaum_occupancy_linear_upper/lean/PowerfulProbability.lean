module
public import problems.tenenbaum_occupancy_linear_upper.lean.PowerfulDeterministic
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators Topology
namespace Occupancy
noncomputable section
def powerTauProd (P:Finset ℕ) (v:P→ℕ):ℝ := ∏ i:↥P,powerTau (v i)

theorem powerTauProd_pos (P:Finset ℕ) (v:P→ℕ) : 0 < powerTauProd P v :=
  prod_pos (fun i _=>by unfold powerTau; positivity)

theorem powerTauProd_integrable (P:Finset ℕ) (hp:∀ i : ↥P,(2 : ℕ) ≤ i.val) :
    Integrable (powerTauProd P) (powerGeom P hp) := by
  unfold powerTauProd powerGeom geometricPrimeModel
  rw [Measure.infinitePi_eq_pi]
  exact Integrable.fintype_prod (fun i=>powerTau_integrable i.val (hp i))

def powerTauConstant : ℝ := Real.exp (4*(∑' n:ℕ,1/(n:ℝ)^2))

theorem powerTauConstant_pos : 0<powerTauConstant := Real.exp_pos _

theorem powerTauProd_mean (P:Finset ℕ) (hp:∀ i : ↥P,(2 : ℕ) ≤ i.val) :
    (∫ v,powerTauProd P v ∂powerGeom P hp) ≤ powerTauConstant := by
  unfold powerTauProd powerGeom geometricPrimeModel powerTauConstant
  rw [Measure.infinitePi_eq_pi]
  rw [integral_fintype_prod_eq_prod (fun _=>powerTau)]
  calc
    _ ≤ ∏ i:↥P,(1+4/(i.val:ℝ)^2) := Finset.prod_le_prod₀
      (fun i _=>integral_nonneg powerTau_nonneg) (fun i _=>powerTau_mean_le i.val (hp i))
    _ ≤ ∏ i:↥P,Real.exp (4/(i.val:ℝ)^2) := Finset.prod_le_prod₀
      (fun _ _=>by positivity) (fun _ _=>by simpa [add_comm] using Real.add_one_le_exp (4/(_ :ℝ)^2))
    _ = Real.exp (∑ i:↥P,4/(i.val:ℝ)^2) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_coe_sort P (fun n=>4/(n:ℝ)^2)]
      simp_rw [div_eq_mul_inv]
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa [one_div] using (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).sum_le_tsum P (fun n _=>by positivity)

def baselineProduct (P:Finset ℕ) (v:P→ℕ):ℕ :=
  smoothModel (fun i:P=>i.val) (fun i=>baselineExp (v i))

def pairedExponent {P:Finset ℕ}
    (ω:(P→ℕ) × ((P→ℕ) × (P→Bool))) : P→ℕ :=
  fun i=>markedExponent (ω.1 i,ω.2.1 i,ω.2.2 i)

theorem paired_power_law (P:Finset ℕ) (hp:∀i : ↥P,(2 : ℕ) ≤ i.val) :
    ((powerGeom P hp).prod ((powerGeom P hp).prod (powerThin P))).map pairedExponent =
      powerGeom P hp := by
  rw [←regroup_power_law,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  exact finite_power_exponent_law P hp

theorem finite_geom_upper_from_baseline (P:Finset ℕ) (hp:∀ i : ↥P,i.val.Prime) (C z:ℝ)
    (hC:0≤C) (hz:0<z)
    (hs : ∀ t:ℝ,0<t→(powerGeom P (fun i=>(hp i).two_le)).real
      {v|occupancy (baselineProduct P v)≤t} ≤ C*t) :
    (powerGeom P (fun i=>(hp i).two_le)).real
      {v|occupancy (smoothModel (fun i:P=>i.val) v)≤z} ≤ C*z*powerTauConstant := by
  classical
  let μ:=powerGeom P (fun i=>(hp i).two_le)
  let ν:=powerThin P
  let E : Set (P→ℕ) := {v|occupancy (smoothModel (fun i:P=>i.val) v)≤z}
  let G : Set ((P→ℕ) × (P→ℕ)) := {w|occupancy (baselineProduct P w.2)≤z*powerTauProd P w.1}
  let F : Set ((P→ℕ) × ((P→ℕ) × (P→Bool))) :=
    {w|occupancy (baselineProduct P w.2.1)≤z*powerTauProd P w.1}
  have hmass : μ.real E = (μ.prod (μ.prod ν)).real (pairedExponent ⁻¹' E) := by
    have H : (μ.prod (μ.prod ν)).map pairedExponent=μ := paired_power_law P (fun i=>(hp i).two_le)
    calc
      _ = ((μ.prod (μ.prod ν)).map pairedExponent).real E := by rw [H]
      _ = _ := by rw [measureReal_def,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,←measureReal_def]
  have hsubset : pairedExponent ⁻¹' E ⊆ F := by
    intro w hw
    have H := baseline_le_powerOccupancy P hp (fun i=>(w.1 i,w.2.1 i,w.2.2 i))
    change occupancy (baselineProduct P w.2.1)≤z*powerTauProd P w.1
    exact H.trans (mul_le_mul_of_nonneg_right hw (powerTauProd_pos P _).le)
  have heq : (μ.prod (μ.prod ν)).real F = (μ.prod μ).real G := by
    have hmap := (measurePreserving_prodAssoc μ μ ν).map_eq
    rw [measureReal_def,←hmap,Measure.map_apply (MeasurableEquiv.prodAssoc.measurable) MeasurableSet.of_discrete]
    have he : (MeasurableEquiv.prodAssoc : ((P→ℕ) × (P→ℕ)) × (P→Bool) ≃ᵐ (P→ℕ) × ((P→ℕ) × (P→Bool))) ⁻¹' F = G ×ˢ (Set.univ : Set (P→Bool)) := by
      ext w
      rcases w with ⟨⟨a,b⟩,c⟩
      change (occupancy (baselineProduct P b)≤z*powerTauProd P a) ↔ _
      simp [G]
    rw [he,Measure.prod_prod,measure_univ,mul_one,←measureReal_def]
  have hG : (μ.prod μ).real G ≤ C*z*powerTauConstant := by
    have hInt : Integrable (G.indicator (1 : ((P→ℕ) × (P→ℕ))→ℝ)) (μ.prod μ) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (ae_of_all _ (fun x=>by by_cases hx:x∈G <;> simp [hx]))
    rw [←integral_indicator_one (μ:=μ.prod μ) (MeasurableSet.of_discrete : MeasurableSet G),integral_prod _ hInt]
    have hsec (v:P→ℕ) : (∫ y,G.indicator (1 : ((P→ℕ) × (P→ℕ))→ℝ) (v,y) ∂μ) =
      μ.real {y|occupancy (baselineProduct P y)≤z*powerTauProd P v} := by
      rw [←integral_indicator_one (μ:=μ) (MeasurableSet.of_discrete : MeasurableSet {y|occupancy (baselineProduct P y)≤z*powerTauProd P v})]
      rfl
    simp_rw [hsec]
    calc
      _ ≤ ∫ v,C*z*powerTauProd P v ∂μ := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun _=>measureReal_nonneg)
        · exact (powerTauProd_integrable P (fun i=>(hp i).two_le)).const_mul _
        · exact ae_of_all _ (fun v=>by simpa [mul_assoc] using hs _ (mul_pos hz (powerTauProd_pos P v)))
      _ = C*z*(∫ v,powerTauProd P v ∂μ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (powerTauProd_mean P (fun i=>(hp i).two_le)) (mul_nonneg hC hz.le)
  change μ.real E≤_
  rw [hmass]
  exact (measureReal_mono hsubset (measure_ne_top _ _)).trans (heq ▸ hG)

#print axioms finite_geom_upper_from_baseline


end
end Occupancy

