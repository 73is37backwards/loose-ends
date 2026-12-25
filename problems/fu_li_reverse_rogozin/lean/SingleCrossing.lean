module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {Ω:Type*} [MeasurableSpace Ω]

/-- A zero-mass difference with a single sign crossing remains nonnegative
after reweighting by a monotone factor. The ordering is expressed directly on
positive and negative points; no continuity or arbitrary threshold is needed. -/
theorem weighted_crossing_nonneg (μ:Measure Ω) (S:Set Ω) (hS:∀ᵐ y ∂μ,y∈S)
    (d q:Ω→ℝ) (hd:Integrable d μ) (hqd:Integrable (fun y=>q y*d y) μ)
    (hz:∫ y,d y ∂μ=0)
    (hcross:∀ a∈S,∀ b∈S, 0<d a → d b<0 → q b≤q a) :
    0≤∫ y,q y*d y ∂μ := by
  by_cases hp : ∃ a∈S,0<d a
  · obtain ⟨a,ha,ha'⟩:=hp
    by_cases hn : ∃ b∈S,d b<0
    · obtain ⟨b,hb,hb'⟩:=hn
      let T : Set ℝ := {z | ∃ y∈S,d y<0 ∧ q y=z}
      have hne : T.Nonempty := ⟨q b, b,hb,hb',rfl⟩
      have hbounded : BddAbove T := ⟨q a, fun z hz=>by
        obtain ⟨y,hy,hy',rfl⟩:=hz
        exact hcross a ha y hy ha' hy'⟩
      let c := sSup T
      have hneg (y:Ω) (hy:y∈S) (hy':d y<0) : q y≤c := le_csSup hbounded ⟨y,hy,hy',rfl⟩
      have hpos (y:Ω) (hy:y∈S) (hy':0<d y) : c≤q y := csSup_le hne
        (fun z hz=>by obtain ⟨w,hw,hw',rfl⟩:=hz;exact hcross y hy w hw hy' hw')
      have H : ∀ᵐ y ∂μ, c*d y≤q y*d y := by
        filter_upwards [hS] with y hy
        by_cases hy':0<d y
        · exact mul_le_mul_of_nonneg_right (hpos y hy hy') hy'.le
        by_cases hy'':d y<0
        · exact mul_le_mul_of_nonpos_right (hneg y hy hy'') hy''.le
        have h0 : d y=0 := by linarith
        simp [h0]
      have hmon := integral_mono_ae (hd.const_mul c) hqd H
      rw [integral_const_mul,hz,mul_zero] at hmon
      exact hmon
    · have hnn : 0≤ᵐ[μ] d := hS.mono fun y hy=>le_of_not_gt fun h=>hn ⟨y,hy,h⟩
      have he := (integral_eq_zero_iff_of_nonneg_ae hnn hd).mp hz
      have hq : (fun y=>q y*d y)=ᵐ[μ] 0 := he.mono fun y hy=>by simp [hy]
      rw [integral_congr_ae hq]
      change 0≤∫ y, (0:ℝ) ∂μ
      simp
  · have hnn : 0≤ᵐ[μ] (fun y=>-d y) := hS.mono fun y hy=>by
      have h : ¬0<d y := fun h=>hp ⟨y,hy,h⟩
      change 0≤ -d y
      linarith
    have hz' : ∫ y,-d y ∂μ=0 := by rw [integral_neg,hz,neg_zero]
    have he := (integral_eq_zero_iff_of_nonneg_ae hnn hd.neg).mp hz'
    have hq : (fun y=>q y*d y)=ᵐ[μ] 0 := he.mono fun y hy=>by
      have h : d y=0 := by simpa using hy
      simp [h]
    rw [integral_congr_ae hq]
    change 0≤∫ y, (0:ℝ) ∂μ
    simp

lemma exists_nonneg_of_zero (μ:Measure Ω) (S:Set Ω) (hS:∀ᵐ y ∂μ,y∈S)
    (hm:μ univ≠0) (d:Ω→ℝ) (hd:Integrable d μ) (hz:∫ y,d y ∂μ=0) :
    ∃ y∈S,0≤d y := by
  by_contra! h
  have hn : ∀ᵐ y ∂μ,d y<0 := hS.mono fun y hy=>h y hy
  have hz' : ∫ y,-d y ∂μ=0 := by rw [integral_neg,hz,neg_zero]
  have hnn : 0≤ᵐ[μ] (fun y=>-d y) := hn.mono fun y hy=>by change 0≤ -d y; linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hd.neg).mp hz'
  have hf : ∀ᵐ y ∂μ, False := by
    filter_upwards [hn,he] with y hy hy'
    change -d y=0 at hy'
    linarith
  exact hm (by simpa [ae_iff] using hf)

/-- If two weighted measures on opposite sides have equal total differences
and the superlevel of the difference has interval convexity, monotone
weights compare in opposite directions. This is the deterministic elementary
replacement for one-dimensional localization in the AL reduction. -/
theorem two_side_crossing (μ ν:Measure ℝ) (x:ℝ)
    (hμ:∀ᵐ y ∂μ,y≤x) (hν:∀ᵐ y ∂ν,x≤y)
    (hm:μ univ≠0) (hn:ν univ≠0)
    (d q r:ℝ→ℝ)
    (hdμ:Integrable d μ) (hdν:Integrable d ν)
    (hq:Integrable (fun y=>q y*d y) μ) (hr:Integrable (fun y=>r y*d y) ν)
    (hzμ:∫ y,d y ∂μ=0) (hzν:∫ y,d y ∂ν=0)
    (hconv:Convex ℝ {y|0≤d y}) (hqmono:MonotoneOn q (Iic x)) (hrmono:MonotoneOn r (Ici x)) :
    0≤(∫ y,q y*d y ∂μ) ∧ (∫ y,r y*d y ∂ν)≤0 := by
  obtain ⟨a,ha,ha'⟩:=exists_nonneg_of_zero μ (Iic x) hμ hm d hdμ hzμ
  obtain ⟨b,hb,hb'⟩:=exists_nonneg_of_zero ν (Ici x) hν hn d hdν hzν
  constructor
  · apply weighted_crossing_nonneg μ (Iic x) hμ d q hdμ hq hzμ
    intro u hu v hv hu' hv'
    apply hqmono hv hu
    by_contra! H
    have hvb : v≤b := hv.trans hb
    have hh : v∈Icc u b := ⟨H.le,hvb⟩
    have hcv : v∈{y|0≤d y} :=
      (hconv.segment_subset (show u∈{y|0≤d y} from hu'.le) hb')
      (by rwa [segment_eq_Icc (H.le.trans hvb)])
    exact (not_le_of_gt hv') hcv
  · have hneg : 0≤∫ y,r y*(-d y) ∂ν := by
      apply weighted_crossing_nonneg ν (Ici x) hν (fun y=>-d y) r hdν.neg
      · have h := hr.neg
        simpa [mul_neg] using h
      · rw [integral_neg,hzν,neg_zero]
      · intro u hu v hv hu' hv'
        apply hrmono hv hu
        by_contra! H
        have hau : a≤u := ha.trans hu
        have hh : u∈Icc a v := ⟨hau,H.le⟩
        have hc : u∈{y|0≤d y} := (hconv.segment_subset ha' (by change 0≤d v; linarith))
          (by rwa [segment_eq_Icc (hau.trans H.le)])
        change 0≤d u at hc
        linarith
    simp only [mul_neg,integral_neg] at hneg
    linarith

theorem two_side_crossing_sets (μ ν:Measure ℝ) (x:ℝ) (S T:Set ℝ)
    (hS:S⊆Iic x) (hT:T⊆Ici x)
    (hμ:∀ᵐ y ∂μ,y∈S) (hν:∀ᵐ y ∂ν,y∈T)
    (hm:μ univ≠0) (hn:ν univ≠0)
    (d q r:ℝ→ℝ)
    (hdμ:Integrable d μ) (hdν:Integrable d ν)
    (hq:Integrable (fun y=>q y*d y) μ) (hr:Integrable (fun y=>r y*d y) ν)
    (hzμ:∫ y,d y ∂μ=0) (hzν:∫ y,d y ∂ν=0)
    (hconv:Convex ℝ {y|0≤d y}) (hqmono:MonotoneOn q S) (hrmono:MonotoneOn r T) :
    0≤(∫ y,q y*d y ∂μ) ∧ (∫ y,r y*d y ∂ν)≤0 := by
  obtain ⟨a,ha,ha'⟩:=exists_nonneg_of_zero μ S hμ hm d hdμ hzμ
  obtain ⟨b,hb,hb'⟩:=exists_nonneg_of_zero ν T hν hn d hdν hzν
  constructor
  · apply weighted_crossing_nonneg μ S hμ d q hdμ hq hzμ
    intro u hu v hv hu' hv'
    apply hqmono hv hu
    by_contra! H
    have hvb : v≤b := (hS hv).trans (hT hb)
    have hh : v∈Icc u b := ⟨H.le,hvb⟩
    have hcv : v∈{y|0≤d y} :=
      (hconv.segment_subset (show u∈{y|0≤d y} from hu'.le) hb')
      (by rwa [segment_eq_Icc (H.le.trans hvb)])
    exact (not_le_of_gt hv') hcv
  · have hneg : 0≤∫ y,r y*(-d y) ∂ν := by
      apply weighted_crossing_nonneg ν T hν (fun y=>-d y) r hdν.neg
      · have h := hr.neg
        simpa [mul_neg] using h
      · rw [integral_neg,hzν,neg_zero]
      · intro u hu v hv hu' hv'
        apply hrmono hv hu
        by_contra! H
        have hau : a≤u := (hS ha).trans (hT hu)
        have hh : u∈Icc a v := ⟨hau,H.le⟩
        have hc : u∈{y|0≤d y} := (hconv.segment_subset ha' (by change 0≤d v; linarith))
          (by rwa [segment_eq_Icc (hau.trans H.le)])
        change 0≤d u at hc
        linarith
    simp only [mul_neg,integral_neg] at hneg
    linarith

#print axioms weighted_crossing_nonneg
#print axioms two_side_crossing
#print axioms two_side_crossing_sets
end ReverseRogozin.Heterogeneous
