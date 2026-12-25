module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
set_option maxHeartbeats 150000
namespace DistanceVariance.RealNegativeType
open Set MeasureTheory

private def cut (t x : ℝ) : ℝ := if t < x then 1 else 0
private def gap (x y t : ℝ) : ℝ := cut t x + cut t y - 2 * (cut t x * cut t y)

private lemma gap_ind (x y : ℝ) :
    gap x y = (Ico (min x y) (max x y)).indicator (fun _ => (1:ℝ)) := by
  ext t
  rcases le_total x y with h|h
  · simp only [gap,cut,Set.indicator,mem_Ico,min_eq_left h,max_eq_right h]
    split_ifs <;> grind
  · simp only [gap,cut,Set.indicator,mem_Ico,min_eq_right h,max_eq_left h]
    split_ifs <;> grind

private lemma gap_nonneg (x y t : ℝ) : 0 ≤ gap x y t := by
  rw [gap_ind]; exact indicator_nonneg (fun _ _ => zero_le_one) _

private lemma gap_int (x y : ℝ) : Integrable (gap x y) volume := by
  rw [gap_ind, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

private lemma gap_integ (x y : ℝ) : ∫ t, gap x y t = |x-y| := by
  rw [gap_ind, integral_indicator measurableSet_Ico, setIntegral_const,
      Real.volume_real_Ico_of_le min_le_max, max_sub_min_eq_abs]
  simpa using abs_sub_comm y x

private lemma cut_meas {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => cut (f x) (g x)) :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const

private lemma cut_int (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Integrable (cut t) μ := by
  apply (integrable_const (1:ℝ)).mono' (cut_meas measurable_const measurable_id).aestronglyMeasurable
  exact ae_of_all _ fun x => by unfold cut; split <;> norm_num

private def p (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, cut t x ∂μ
private def integrand (μ ν : Measure ℝ) (t : ℝ) : ℝ :=
  p μ t + p ν t - 2*(p μ t*p ν t)

private lemma gap_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    ∫ w : ℝ × ℝ, gap w.1 w.2 t ∂μ.prod ν = integrand μ ν t := by
  have hf := (cut_int μ t).comp_fst ν
  have hg := (cut_int ν t).comp_snd μ
  have hp := (cut_int μ t).smul_prod (cut_int ν t)
  change Integrable (fun w : ℝ × ℝ => cut t w.1 * cut t w.2) (μ.prod ν) at hp
  unfold gap integrand p
  have hsum : Integrable (fun z : ℝ × ℝ => cut t z.1 + cut t z.2) (μ.prod ν) := hf.add hg
  rw [integral_sub hsum (hp.const_mul 2), integral_add hf hg, integral_const_mul,
      integral_prod_mul,integral_prod _ hf,integral_prod _ hg]
  simp

private lemma gap_meas : Measurable (fun z : (ℝ × ℝ) × ℝ => gap z.1.1 z.1.2 z.2) := by
  unfold gap
  have hx : Measurable (fun z : (ℝ × ℝ) × ℝ => cut z.2 z.1.1) :=
    cut_meas measurable_snd (measurable_fst.comp measurable_fst)
  have hy : Measurable (fun z : (ℝ × ℝ) × ℝ => cut z.2 z.1.2) :=
    cut_meas measurable_snd (measurable_snd.comp measurable_fst)
  exact ((hx.add hy).sub (measurable_const.mul (hx.mul hy)))

private lemma gap_joint (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    Integrable (fun z : (ℝ × ℝ) × ℝ => gap z.1.1 z.1.2 z.2) ((μ.prod ν).prod volume) := by
  apply (integrable_prod_iff (μ := μ.prod ν) (ν := volume)
    (f := fun z : (ℝ × ℝ) × ℝ => gap z.1.1 z.1.2 z.2) gap_meas.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all (μ.prod ν) (fun x : ℝ × ℝ => gap_int x.1 x.2)
  · have hh : Integrable (fun z : ℝ × ℝ => z.1 - z.2) (μ.prod ν) :=
      (hμ.comp_fst ν).sub (hν.comp_snd μ)
    have hn (x y t : ℝ) : ‖gap x y t‖ = gap x y t := Real.norm_of_nonneg (gap_nonneg x y t)
    change Integrable (fun x : ℝ × ℝ => ∫ t : ℝ, ‖gap x.1 x.2 t‖) (μ.prod ν)
    simp_rw [hn,gap_integ]
    exact hh.norm

private lemma layer (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    Integrable (integrand μ ν) volume ∧
      (∫ w : ℝ × ℝ, |w.1-w.2| ∂μ.prod ν) = ∫ t, integrand μ ν t := by
  have h := gap_joint μ ν hμ hν
  constructor
  · simpa only [gap_prod] using h.integral_prod_right
  · have eq := integral_integral_swap (f := fun (w : ℝ × ℝ) (t : ℝ) => gap w.1 w.2 t) h
    simpa only [gap_integ,gap_prod] using eq

/-- Conditional negative type of the real distance, for arbitrary probability laws with
finite first moment: this is an inequality of their actual pair-distance integrals. -/
theorem real_distance_negative_type (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    (∫ w : ℝ × ℝ, |w.1-w.2| ∂μ.prod μ) + (∫ w : ℝ × ℝ, |w.1-w.2| ∂ν.prod ν) ≤
    2*(∫ w : ℝ × ℝ, |w.1-w.2| ∂μ.prod ν) := by
  obtain ⟨h1,e1⟩ := layer μ μ hμ hμ
  obtain ⟨h2,e2⟩ := layer ν ν hν hν
  obtain ⟨h3,e3⟩ := layer μ ν hμ hν
  rw [e1,e2,e3,← integral_add h1 h2,← integral_const_mul]
  apply integral_mono (h1.add h2) (h3.const_mul 2)
  intro t
  dsimp [integrand]
  nlinarith only [sq_nonneg (p μ t - p ν t)]

private lemma tail_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    p μ t = 1 - ProbabilityTheory.cdf μ t := by
  have hc : cut t = (Ioi t).indicator (fun _ => (1:ℝ)) := by ext x; rfl
  unfold p
  rw [hc, integral_indicator measurableSet_Ioi, setIntegral_const,ProbabilityTheory.cdf_eq_real,
    ← compl_Iic,measureReal_compl measurableSet_Iic]
  simp

/-- A zero energy distance forces equality of the whole real laws, including atoms. -/
theorem eq_of_real_energy_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    (heq : (∫ w : ℝ × ℝ, |w.1-w.2| ∂μ.prod μ) + (∫ w : ℝ × ℝ, |w.1-w.2| ∂ν.prod ν) =
    2*(∫ w : ℝ × ℝ, |w.1-w.2| ∂μ.prod ν)) : μ = ν := by
  obtain ⟨h1,e1⟩ := layer μ μ hμ hμ
  obtain ⟨h2,e2⟩ := layer ν ν hν hν
  obtain ⟨h3,e3⟩ := layer μ ν hμ hν
  rw [e1,e2,e3,← integral_add h1 h2,← integral_const_mul] at heq
  have point (t : ℝ) : integrand μ μ t + integrand ν ν t ≤ 2*integrand μ ν t := by
    unfold integrand; nlinarith only [sq_nonneg (p μ t-p ν t)]
  have aeEq := (integral_eq_iff_of_ae_le (h1.add h2) (h3.const_mul 2) (ae_of_all _ point)).mp heq
  have hCDF : ∀ᵐ t : ℝ ∂volume, ProbabilityTheory.cdf μ t = ProbabilityTheory.cdf ν t := by
    filter_upwards [aeEq] with t ht
    change integrand μ μ t + integrand ν ν t = 2*integrand μ ν t at ht
    simp only [integrand] at ht
    have hh : p μ t = p ν t := by nlinarith only [ht,sq_nonneg (p μ t-p ν t)]
    rw [tail_cdf,tail_cdf] at hh
    linarith only [hh]
  apply Measure.eq_of_cdf
  ext x
  let D := {t : ℝ | ProbabilityTheory.cdf μ t = ProbabilityTheory.cdf ν t}
  have hd : Dense D := Measure.dense_of_ae hCDF
  let T := Ioi x ∩ D
  have hinc : Ioi x ⊆ closure T := fun y hy => isOpen_Ioi.inter_closure ⟨hy,hd y⟩
  have hc : x ∈ closure T := closure_minimal hinc isClosed_closure (by simp)
  have : (nhdsWithin x T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hsub : T ⊆ Ici x := inter_subset_left.trans Ioi_subset_Ici_self
  have eqa : (ProbabilityTheory.cdf μ : ℝ → ℝ) =ᶠ[nhdsWithin x T] ProbabilityTheory.cdf ν :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun _ h => h.2)
  exact tendsto_nhds_unique (((ProbabilityTheory.cdf μ).right_continuous x).mono hsub |>.congr' eqa)
    (((ProbabilityTheory.cdf ν).right_continuous x).mono hsub)

end DistanceVariance.RealNegativeType
#print axioms DistanceVariance.RealNegativeType.real_distance_negative_type

#print axioms DistanceVariance.RealNegativeType.eq_of_real_energy_eq
