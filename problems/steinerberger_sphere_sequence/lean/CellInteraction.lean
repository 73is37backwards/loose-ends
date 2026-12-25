module

public import problems.steinerberger_sphere_sequence.lean.PairScaling
public import problems.steinerberger_sphere_sequence.lean.SpherePowerEnergy

@[expose] public section


noncomputable section
namespace SphereSequence
open MeasureTheory Set Metric
open scoped ENNReal NNReal

section Generic
variable {P X : Type*} [MeasurableSpace P] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [SecondCountableTopology X]

/-- The pullback of a distance power by two measurable charts. -/
def chartKernel (α:ℝ) (F G:P→X) (z:P×P) := dist (F z.1) (G z.2)^α

lemma chartKernel_integrable (α:ℝ) (ha:0≤α) {F G:P→X} (hF:Measurable F) (hG:Measurable G)
    (μ ν:Measure P) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (chartKernel α F G) (μ.prod ν) := by
  have : IsFiniteMeasure (μ.map F) := Measure.isFiniteMeasure_map μ F
  have : IsFiniteMeasure (ν.map G) := Measure.isFiniteMeasure_map ν G
  have H := kernel_integrable α ha (μ.map F) (ν.map G)
  rw [Measure.map_prod_map μ ν hF hG] at H
  exact (integrable_map_measure (by fun_prop) (hF.prodMap hG).aemeasurable).mp H

omit [CompactSpace X] in
lemma crossEnergy_map (α:ℝ) (ha:0≤α) {F G:P→X} (hF:Measurable F) (hG:Measurable G)
    (μ ν:Measure P) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    crossEnergy α (μ.map F) (ν.map G)=∫ z, chartKernel α F G z ∂μ.prod ν := by
  unfold crossEnergy
  rw [Measure.map_prod_map μ ν hF hG,integral_map (hF.prodMap hG).aemeasurable (by fun_prop)]
  rfl

omit [CompactSpace X] in
lemma crossEnergy_map_const (α:ℝ) (ha:0≤α) {F G:P→X} (hF:Measurable F) (hG:Measurable G)
    (μ ν:Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c d:P) :
    (∫ z, chartKernel α F (fun _=>G d) z ∂μ.prod ν)=crossEnergy α (μ.map F) (Measure.dirac (G d)) ∧
    (∫ z, chartKernel α (fun _=>F c) G z ∂μ.prod ν)=crossEnergy α (Measure.dirac (F c)) (ν.map G) ∧
    (∫ z, chartKernel α (fun _=>F c) (fun _=>G d) z ∂μ.prod ν)=crossEnergy α (Measure.dirac (F c)) (Measure.dirac (G d)) := by
  constructor
  · rw [← crossEnergy_map α ha hF measurable_const μ ν, Measure.map_const]
    simp
  constructor
  · rw [← crossEnergy_map α ha measurable_const hG μ ν, Measure.map_const]
    simp
  · rw [← crossEnergy_map α ha measurable_const measurable_const μ ν, Measure.map_const,Measure.map_const]
    simp

def centeredKernel (α:ℝ) (F G:P→X) (c d:P) (z:P×P) : ℝ :=
    chartKernel α F G z-chartKernel α F (fun _=>G d) z-
      chartKernel α (fun _=>F c) G z+chartKernel α (fun _=>F c) (fun _=>G d) z

lemma centered_integrable (α:ℝ) (ha:0≤α) {F G:P→X} (hF:Measurable F) (hG:Measurable G)
    (μ ν:Measure P) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c d:P) :
    Integrable (centeredKernel α F G c d) (μ.prod ν) := by
  unfold centeredKernel
  exact (((chartKernel_integrable α ha hF hG μ ν).sub (chartKernel_integrable α ha hF measurable_const μ ν)).sub
    (chartKernel_integrable α ha measurable_const hG μ ν)).add (chartKernel_integrable α ha measurable_const measurable_const μ ν)

lemma centered_integral (α:ℝ) (ha:0≤α) {F G:P→X} (hF:Measurable F) (hG:Measurable G)
    (μ ν:Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c d:P) :
    (∫ z, centeredKernel α F G c d z ∂μ.prod ν)=
      mixedEnergy α (μ.map F) (Measure.dirac (F c)) (ν.map G) (Measure.dirac (G d)) := by
  have h₁:=chartKernel_integrable α ha hF hG μ ν
  have h₂:=chartKernel_integrable α ha hF (measurable_const (a:=G d)) μ ν
  have h₃:=chartKernel_integrable α ha (measurable_const (a:=F c)) hG μ ν
  have h₄:=chartKernel_integrable α ha (measurable_const (a:=F c)) (measurable_const (a:=G d)) μ ν
  obtain ⟨H₂,H₃,H₄⟩:=crossEnergy_map_const α ha hF hG μ ν c d
  unfold centeredKernel mixedEnergy
  have H := integral_add ((h₁.sub h₂).sub h₃) h₄
  have H' := integral_sub (h₁.sub h₂) h₃
  simp only [Pi.sub_apply] at H H'
  rw [H,H',integral_sub h₁ h₂,H₂,H₃,H₄,←crossEnergy_map α ha hF hG μ ν]

def symCentered (α:ℝ) (F G:P→X) (c d:P) (R S:P→P) (z:P×P) :=
  (centeredKernel α F G c d z + centeredKernel α F G c d (R z.1,z.2) +
   centeredKernel α F G c d (z.1,S z.2) + centeredKernel α F G c d (R z.1,S z.2))/4

lemma symCentered_integral (α:ℝ) (ha:0≤α) {F G:P→X} (hF:Measurable F) (hG:Measurable G)
    (μ ν:Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c d:P)
    {R S:P→P} (hR:Measurable R) (hS:Measurable S) (hμ:μ.map R=μ) (hν:ν.map S=ν) :
    (∫ z, symCentered α F G c d R S z ∂μ.prod ν) =
      mixedEnergy α (μ.map F) (Measure.dirac (F c)) (ν.map G) (Measure.dirac (G d)) := by
  let K := centeredKernel α F G c d
  have hint : Integrable K (μ.prod ν) := centered_integrable α ha hF hG μ ν c d
  have mk (R' S':P→P) (hR':Measurable R') (hS':Measurable S') (hμ':μ.map R'=μ) (hν':ν.map S'=ν) :
      Integrable (fun z:P×P=>K (R' z.1,S' z.2)) (μ.prod ν) ∧
      (∫ z:P×P, K (R' z.1,S' z.2) ∂μ.prod ν)=∫ z:P×P,K z ∂μ.prod ν := by
    have H : (μ.prod ν).map (Prod.map R' S')=μ.prod ν := by
      rw [←Measure.map_prod_map μ ν hR' hS',hμ',hν']
    have hma : AEMeasurable (Prod.map R' S') (μ.prod ν):=(hR'.prodMap hS').aemeasurable
    have hK : AEStronglyMeasurable K ((μ.prod ν).map (Prod.map R' S')) := by
      rw [H]; exact hint.aestronglyMeasurable
    exact ⟨(integrable_map_measure hK hma).mp (by rwa [H]),by change (∫ z, K (Prod.map R' S' z) ∂μ.prod ν)=_; rw [←integral_map hma hK,H]⟩
  obtain ⟨h₂,H₂⟩:=mk R id hR measurable_id hμ (Measure.map_id)
  obtain ⟨h₃,H₃⟩:=mk id S measurable_id hS Measure.map_id hν
  obtain ⟨h₄,H₄⟩:=mk R S hR hS hμ hν
  unfold symCentered
  change (∫ z:P×P, (K z+K (R z.1,z.2)+K (z.1,S z.2)+K (R z.1,S z.2))/4 ∂μ.prod ν)=_
  rw [integral_div]
  have H := integral_add ((hint.add h₂).add h₃) h₄
  have H' := integral_add (hint.add h₂) h₃
  have H'' := integral_add hint h₂
  simp only [Pi.add_apply,id_eq] at H H' H'' H₂ H₃
  rw [H,H',H'',H₂,H₃,H₄]
  rw [show (∫ z, K z ∂μ.prod ν)+(∫ z, K z ∂μ.prod ν)+(∫ z, K z ∂μ.prod ν)+(∫ z, K z ∂μ.prod ν)=4*(∫ z, K z ∂μ.prod ν) by ring]
  rw [mul_div_cancel_left₀ _ (by norm_num: (4:ℝ)≠0)]
  exact centered_integral α ha hF hG μ ν c d

omit [CompactSpace X] in
lemma symCentered_measurable (α:ℝ) (_ha:0≤α) {F G:P→X} (hF:Measurable F) (hG:Measurable G)
    (c d:P) {R S:P→P} (hR:Measurable R) (hS:Measurable S) : Measurable (symCentered α F G c d R S) := by
  unfold symCentered centeredKernel chartKernel
  fun_prop

lemma mixed_bound_of_symCentered (α:ℝ) (ha:0≤α) {F G:P→X} (hF:Measurable F) (hG:Measurable G)
    (μ μ' ν ν':Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (c d:P) {R S:P→P} (hR:Measurable R) (hS:Measurable S)
    (hμ:μ.map R=μ) (hμ':μ'.map R=μ') (hν:ν.map S=ν) (hν':ν'.map S=ν')
    {U V:Set P} (hU:MeasurableSet U) (hV:MeasurableSet V)
    (hμU:∀ᵐ u ∂μ,u∈U) (hμ'U:∀ᵐ u ∂μ',u∈U) (hνV:∀ᵐ v ∂ν,v∈V) (hν'V:∀ᵐ v ∂ν',v∈V)
    {B:ℝ} (_hB:0≤B) (hpoint:∀ u∈U,∀ v∈V, |symCentered α F G c d R S (u,v)|≤B) :
    |mixedEnergy α (μ.map F) (μ'.map F) (ν.map G) (ν'.map G)|≤4*B := by
  have I (μ₀ ν₀:Measure P) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
      (hμ₀:μ₀.map R=μ₀) (hν₀:ν₀.map S=ν₀) (hU₀:∀ᵐ u ∂μ₀,u∈U) (hV₀:∀ᵐ v ∂ν₀,v∈V) :
      |mixedEnergy α (μ₀.map F) (Measure.dirac (F c)) (ν₀.map G) (Measure.dirac (G d))|≤B := by
    rw [←symCentered_integral α ha hF hG μ₀ ν₀ c d hR hS hμ₀ hν₀,←Real.norm_eq_abs]
    have hAE : ∀ᵐ z ∂μ₀.prod ν₀, ‖symCentered α F G c d R S z‖≤B := by
      have H : ∀ᵐ z ∂μ₀.prod ν₀, z.1∈U ∧ z.2∈V := by
        apply (Measure.ae_prod_mem_iff_ae_ae_mem (μ:=μ₀) (ν:=ν₀) (hU.prod hV)).mpr
        filter_upwards [hU₀] with u hu
        filter_upwards [hV₀] with v hv
        exact ⟨hu,hv⟩
      filter_upwards [H] with z hz
      exact (Real.norm_eq_abs _).symm ▸ hpoint z.1 hz.1 z.2 hz.2
    have h := norm_integral_le_of_norm_le_const (μ:=μ₀.prod ν₀) (C:=B) hAE
    simpa using h
  have h₁:=I μ ν hμ hν hμU hνV
  have h₂:=I μ ν' hμ hν' hμU hν'V
  have h₃:=I μ' ν hμ' hν hμ'U hνV
  have h₄:=I μ' ν' hμ' hν' hμ'U hν'V
  have He : mixedEnergy α (μ.map F) (μ'.map F) (ν.map G) (ν'.map G) =
    mixedEnergy α (μ.map F) (Measure.dirac (F c)) (ν.map G) (Measure.dirac (G d)) -
    mixedEnergy α (μ.map F) (Measure.dirac (F c)) (ν'.map G) (Measure.dirac (G d)) -
    mixedEnergy α (μ'.map F) (Measure.dirac (F c)) (ν.map G) (Measure.dirac (G d)) +
    mixedEnergy α (μ'.map F) (Measure.dirac (F c)) (ν'.map G) (Measure.dirac (G d)) := by unfold mixedEnergy;ring
  rw [He,abs_le]
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith

end Generic
end SphereSequence
#print axioms SphereSequence.mixed_bound_of_symCentered
