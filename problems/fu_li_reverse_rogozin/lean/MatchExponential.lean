module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Exponential tilt of a finite measure. -/
def expMoment (μ:Measure ℝ) (k:ℝ) : ℝ := ∫ y, Real.exp (k*y) ∂μ

lemma expMoment_integrable (μ:Measure ℝ) [IsFiniteMeasure μ] {D:ℝ}
    (_hD:0≤D) (hμ:∀ᵐ y ∂μ, |y|≤D) (k:ℝ) :
    Integrable (fun y=>Real.exp (k*y)) μ := by
  apply Integrable.of_bound (by fun_prop) (Real.exp (|k| *D))
  filter_upwards [hμ] with y hy
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    k*y ≤ |k*y| := le_abs_self _
    _ = |k| *|y| := abs_mul _ _
    _ ≤ |k| *D := mul_le_mul_of_nonneg_left hy (abs_nonneg _)

lemma expMoment_continuous (μ:Measure ℝ) [IsFiniteMeasure μ] {D:ℝ}
    (_hD:0≤D) (hμ:∀ᵐ y ∂μ, |y|≤D) : Continuous (expMoment μ) := by
  rw [continuous_iff_continuousAt]
  intro k
  unfold ContinuousAt expMoment
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>Real.exp ((|k|+1)*D))
  · exact Eventually.of_forall fun j=>by fun_prop
  · have hh : ∀ᶠ j : ℝ in 𝓝 k, |j| < |k|+1 := by
      exact (continuous_abs.continuousAt.eventually_lt (continuous_const.continuousAt) (by linarith))
    filter_upwards [hh] with j hj
    filter_upwards [hμ] with y hy
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      j*y ≤ |j*y| := le_abs_self _
      _ = |j| *|y| := abs_mul _ _
      _ ≤ (|k|+1)*D := mul_le_mul hj.le hy (abs_nonneg _) (by positivity)
  · exact integrable_const _
  · exact Eventually.of_forall fun y=>(show ContinuousAt (fun j:ℝ=>Real.exp (j*y)) k by fun_prop).tendsto

lemma expMoment_nonneg (μ:Measure ℝ) (k:ℝ) : 0≤expMoment μ k :=
  integral_nonneg fun _=> (Real.exp_pos _).le

lemma expMoment_pos (μ:Measure ℝ) [IsFiniteMeasure μ] {D:ℝ}
    (hD:0≤D) (hμ:∀ᵐ y ∂μ, |y|≤D) (hm:μ univ≠0) (k:ℝ) :
    0<expMoment μ k := by
  have hh : 0 < μ.real univ := ENNReal.toReal_pos hm (measure_ne_top μ _)
  have he : Real.exp (-|k| *D)*μ.real univ ≤ expMoment μ k := by
    unfold expMoment
    rw [mul_comm (Real.exp (-|k| * D)) (μ.real univ),← smul_eq_mul,← integral_const]
    apply integral_mono_ae (integrable_const _) (expMoment_integrable μ hD hμ k)
    filter_upwards [hμ] with y hy
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left hy (abs_nonneg k)
    rw [← abs_mul] at H
    have := neg_abs_le (k*y)
    nlinarith
  exact (mul_pos (Real.exp_pos _) hh).trans_le he

lemma expMoment_le_mass (μ:Measure ℝ) [IsFiniteMeasure μ] {D:ℝ}
    (hD:0≤D) (hμ:∀ᵐ y ∂μ, |y|≤D) (k:ℝ) (hk:∀ᵐ y ∂μ, k*y≤0) :
    expMoment μ k ≤ μ.real univ := by
  unfold expMoment
  rw [← mul_one (μ.real univ),← smul_eq_mul,← integral_const]
  apply integral_mono_ae (expMoment_integrable μ hD hμ k) (integrable_const _)
  filter_upwards [hk] with y hy
  simpa using Real.exp_le_exp.mpr hy

lemma expMoment_lower (μ:Measure ℝ) [IsFiniteMeasure μ] {D:ℝ}
    (hD:0≤D) (hμ:∀ᵐ y ∂μ, |y|≤D) (k:ℝ) (S:Set ℝ) (hS:MeasurableSet S)
    (b:ℝ) (hb:∀ y∈S, b≤k*y) :
    μ.real S*Real.exp b ≤ expMoment μ k := by
  have hf : Integrable (fun y=>Real.exp (k*y)) μ := expMoment_integrable μ hD hμ k
  have H := integral_mono_ae ((integrable_const (Real.exp b)).indicator hS) hf
    (Eventually.of_forall (fun y=>by
      by_cases hy:y∈S
      · rw [indicator_of_mem hy]; exact Real.exp_le_exp.mpr (hb _ hy)
      · rw [indicator_of_notMem hy]; exact (Real.exp_pos _).le))
  rw [integral_indicator hS,integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at H
  exact H

/-- Match two positive prescribed weighted masses by a single log-affine
function, with no localization theorem: the measures occupy opposite sides
of the split, each with a positive mass at some positive distance from it. -/
theorem match_exp (μ ν:Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D δ : ℝ) (hδ:0<δ) (hD:0≤D)
    (hμ:∀ᵐ y ∂μ, |y|≤D) (hν:∀ᵐ y ∂ν, |y|≤D)
    (hleft:∀ᵐ y ∂μ, y≤0) (hright:∀ᵐ y ∂ν, 0≤y)
    (hml:0<μ.real (Iic (-δ))) (hmr:0<ν.real (Ici δ))
    (L R:ℝ) (hL:0<L) (hR:0<R) :
    ∃ c k:ℝ, 0<c ∧ c*expMoment μ k=L ∧ c*expMoment ν k=R := by
  let f (k:ℝ) := R*expMoment μ k-L*expMoment ν k
  have hf : Continuous f :=
    (continuous_const.mul (expMoment_continuous μ hD hμ)).sub
      (continuous_const.mul (expMoment_continuous ν hD hν))
  let a := μ.real (Iic (-δ))
  let b := ν.real (Ici δ)
  let A := μ.real univ
  let B := ν.real univ
  have ha : 0<a := hml
  have hb : 0<b := hmr
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hB : 0≤B := ENNReal.toReal_nonneg
  let p := (L*B+1)/(R*a*δ)
  let q := (R*A+1)/(L*b*δ)
  have hp:0<p:=div_pos (by positivity) (by positivity)
  have hq:0<q:=div_pos (by positivity) (by positivity)
  have hl := expMoment_lower μ hD hμ (-p) (Iic (-δ)) measurableSet_Iic (p*δ)
    (fun y hy=>by change y≤ -δ at hy; nlinarith [mul_le_mul_of_nonneg_left hy hp.le])
  have hr := expMoment_lower ν hD hν q (Ici δ) measurableSet_Ici (q*δ)
    (fun y hy=>by exact mul_le_mul_of_nonneg_left hy hq.le)
  have hboundL := expMoment_le_mass ν hD hν (-p) (hright.mono fun y hy=>mul_nonpos_of_nonpos_of_nonneg (by linarith) hy)
  have hboundR := expMoment_le_mass μ hD hμ q (hleft.mono fun y hy=>mul_nonpos_of_nonneg_of_nonpos hq.le hy)
  have heL : R*a*p*δ = L*B+1 := by dsimp [p]; field_simp [hR.ne',ha.ne',hδ.ne']
  have heR : L*b*q*δ = R*A+1 := by dsimp [q]; field_simp [hL.ne',hb.ne',hδ.ne']
  have hfl : 0≤f (-p) := by
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p*δ)) (mul_nonneg hR.le ha.le)
    have H1 := mul_le_mul_of_nonneg_left hl hR.le
    have H2 := mul_le_mul_of_nonneg_left hboundL hL.le
    dsimp [f,A,B,a] at *
    nlinarith
  have hfr : f q≤0 := by
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q*δ)) (mul_nonneg hL.le hb.le)
    have H1 := mul_le_mul_of_nonneg_left hr hL.le
    have H2 := mul_le_mul_of_nonneg_left hboundR hR.le
    dsimp [f,A,B,b] at *
    nlinarith
  have hh : (0:ℝ)∈Icc (f q) (f (-p)) := ⟨hfr,hfl⟩
  have hk := intermediate_value_Icc' (show -p≤q by linarith) hf.continuousOn hh
  obtain ⟨k,_,he⟩:=hk
  have hm : μ univ≠0 := by
    intro hz
    have hzero : μ (Iic (-δ))=0 := measure_mono_null (subset_univ _) hz
    simp [Measure.real,hzero] at hml
  have H := expMoment_pos μ hD hμ hm k
  let c := L/expMoment μ k
  refine ⟨c,k,div_pos hL H,?_ ,?_⟩
  · dsimp [c]; field_simp
  · dsimp [f] at he
    dsimp [c]; field_simp
    linarith

/-- The matching lemma translated to any split location. -/
theorem match_exp_at (μ ν:Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x D δ : ℝ) (hδ:0<δ) (hD:0≤D)
    (hμ:∀ᵐ y ∂μ, |y-x|≤D) (hν:∀ᵐ y ∂ν, |y-x|≤D)
    (hleft:∀ᵐ y ∂μ, y≤x) (hright:∀ᵐ y ∂ν, x≤y)
    (hml:0<μ.real (Iic (x-δ))) (hmr:0<ν.real (Ici (x+δ)))
    (L R:ℝ) (hL:0<L) (hR:0<R) :
    ∃ c k:ℝ, 0<c ∧
      (∫ y, c*Real.exp (k*(y-x)) ∂μ)=L ∧
      (∫ y, c*Real.exp (k*(y-x)) ∂ν)=R := by
  let T (y:ℝ):=y-x
  have hT : Measurable T := by dsimp [T]; fun_prop
  let μ' := μ.map T
  let ν' := ν.map T
  have hμ' : ∀ᵐ z ∂μ', |z|≤D := (ae_map_iff hT.aemeasurable (measurableSet_le (show Measurable (fun z:ℝ => |z|) by fun_prop) measurable_const)).2 hμ
  have hν' : ∀ᵐ z ∂ν', |z|≤D := (ae_map_iff hT.aemeasurable (measurableSet_le (show Measurable (fun z:ℝ => |z|) by fun_prop) measurable_const)).2 hν
  have hl' : ∀ᵐ z ∂μ', z≤0 := (ae_map_iff hT.aemeasurable measurableSet_Iic).2
    (hleft.mono (fun y hy=>by dsimp [T]; linarith))
  have hr' : ∀ᵐ z ∂ν', 0≤z := (ae_map_iff hT.aemeasurable measurableSet_Ici).2
    (hright.mono (fun y hy=>by dsimp [T]; linarith))
  have hμmass : μ'.real (Iic (-δ))=μ.real (Iic (x-δ)) := by
    unfold μ' Measure.real
    rw [Measure.map_apply hT measurableSet_Iic]
    have he : T ⁻¹' Iic (-δ)=Iic (x-δ) := by
      ext y
      change y-x≤-δ ↔ y≤x-δ
      constructor <;> intro H <;> linarith
    rw [he]
  have hνmass : ν'.real (Ici δ)=ν.real (Ici (x+δ)) := by
    unfold ν' Measure.real
    rw [Measure.map_apply hT measurableSet_Ici]
    have he : T ⁻¹' Ici δ=Ici (x+δ) := by
      ext y
      change δ≤y-x ↔ x+δ≤y
      constructor <;> intro H <;> linarith
    rw [he]
  obtain ⟨c,k,hc,hL',hR'⟩:=match_exp μ' ν' D δ hδ hD hμ' hν' hl' hr'
    (hμmass ▸ hml) (hνmass ▸ hmr) L R hL hR
  refine ⟨c,k,hc,?_,?_⟩
  · rw [integral_const_mul,←hL']
    congr 1
    unfold expMoment μ'
    rw [integral_map hT.aemeasurable (by fun_prop)]
  · rw [integral_const_mul,←hR']
    congr 1
    unfold expMoment ν'
    rw [integral_map hT.aemeasurable (by fun_prop)]

#print axioms match_exp
#print axioms match_exp_at
end ReverseRogozin.Heterogeneous
