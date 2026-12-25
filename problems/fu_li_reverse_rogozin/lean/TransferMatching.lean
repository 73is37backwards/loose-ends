module

public import problems.fu_li_reverse_rogozin.lean.ExactMatching

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set Filter
open scoped ENNReal NNReal

lemma integral_positive_of_ae (μ:Measure ℝ) (hm:μ univ≠0) (f:ℝ→ℝ)
    (hi:Integrable f μ) (hp:∀ᵐ y ∂μ,0<f y) : 0<∫ y,f y ∂μ := by
  have hn : 0≤ᵐ[μ] f := hp.mono fun _ hy=>hy.le
  have hnn := integral_nonneg_of_ae hn
  by_contra! h
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (le_antisymm h hnn)
  have he' : ∀ᵐ y ∂μ, False := by
    filter_upwards [hp,he] with y hy hy'
    change f y=0 at hy'
    linarith
  exact hm (by simpa [ae_iff] using he')

lemma weightMeasure_ae_ne (S:Set ℝ) (w:ℝ→ℝ) (x:ℝ) :
    ∀ᵐ y ∂weightMeasure S w,y≠x :=
  (ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) x)).filter_mono
    (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le

lemma weightMeasure_nonzero {μ:Measure ℝ} {S:Set ℝ} (h:0<μ.real S) : μ univ≠0 := by
  intro hz
  have H := measure_mono_null (subset_univ S) hz
  simp [Measure.real,H] at h

lemma H_match_compare (F:ℝ→ℝ) (D p q x:ℝ)
    (hD:0<D) (hp:0<p) (hq:0<q) (hpq:p+q=1) (hx:x∈Ioo 0 D)
    (hFnn:∀ y,0≤F y) (hFpos:∀ y∈Ioo 0 D,0<F y) (hLC:LogConcave F)
    (hFi:IntegrableOn F (Icc 0 D)) :
    ∃ c k:ℝ,0<c ∧
      (∫ y in Icc 0 x, B D y*H c k x y) = (∫ y in Icc 0 x, B D y*F y) ∧
      (∫ y in Icc x D, Bq q D y*H c k x y) = (∫ y in Icc x D, Bq q D y*F y) ∧
      (∫ y in Icc 0 x, Ap p y*H c k x y) ≤ (∫ y in Icc 0 x, Ap p y*F y) ∧
      (∫ y in Icc x D, A y*F y) ≤ (∫ y in Icc x D, A y*H c k x y) := by
  have hp1 : p<1 := by linarith
  have hq1 : q<1 := by linarith
  let S := Icc (0:ℝ) x
  let T := Icc x D
  let μ := weightMeasure S (B D)
  let ν := weightMeasure T (Bq q D)
  have hBw : Continuous (B D) := by unfold B; fun_prop
  have hBqw : Continuous (Bq q D) := by unfold Bq B; fun_prop
  let := weightMeasure_finite 0 x (B D) hBw
  let := weightMeasure_finite x D (Bq q D) hBqw
  have hS : MeasurableSet S := measurableSet_Icc
  have hT : MeasurableSet T := measurableSet_Icc
  have hnS : ∀ y∈S,0≤B D y := fun y _=>(Real.exp_pos _).le
  have hnT : ∀ y∈T,0≤Bq q D y := fun y hy=>(Bq_pos q D y hq hq1 hy.2).le
  have hμS : ∀ᵐ y ∂μ,y∈S := weightMeasure_ae S hS _
  have hνT : ∀ᵐ y ∂ν,y∈T := weightMeasure_ae T hT _
  let δ := min x (D-x)/2
  have hδ:0<δ := div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have hδL:δ<x := by dsimp [δ]; linarith [min_le_left x (D-x),hx.1]
  have hδR:δ<D-x := by dsimp [δ]; linarith [min_le_right x (D-x),hx.2]
  have hμm := leftMeasure_pos D x δ hx.1 hδ hδL
  have hνm := rightMeasure_pos D q x δ hq hq1 hx.2 hδ hδR
  have hμ0 : μ univ≠0 := weightMeasure_nonzero hμm
  have hν0 : ν univ≠0 := weightMeasure_nonzero hνm
  have hFS : IntegrableOn F S := hFi.mono_set (Icc_subset_Icc le_rfl hx.2.le)
  have hFT : IntegrableOn F T := hFi.mono_set (Icc_subset_Icc hx.1.le le_rfl)
  have hFμ : Integrable F μ := (weightMeasure_integrable_iff S hS _ F hBw.measurable hnS).2
    (weight_mul_integrable 0 x _ F hBw hFS)
  have hFν : Integrable F ν := (weightMeasure_integrable_iff T hT _ F hBqw.measurable hnT).2
    (weight_mul_integrable x D _ F hBqw hFT)
  have hFμp : ∀ᵐ y ∂μ,0<F y := by
    filter_upwards [hμS,weightMeasure_ae_ne S (B D) 0] with y hy hyn
    exact hFpos y ⟨lt_of_le_of_ne hy.1 (Ne.symm hyn),hy.2.trans_lt hx.2⟩
  have hFνp : ∀ᵐ y ∂ν,0<F y := by
    filter_upwards [hνT,weightMeasure_ae_ne T (Bq q D) D] with y hy hyn
    exact hFpos y ⟨hx.1.trans_le hy.1,lt_of_le_of_ne hy.2 hyn⟩
  let L := ∫ y,F y ∂μ
  let R := ∫ y,F y ∂ν
  have hL : 0<L := integral_positive_of_ae μ hμ0 F hFμ hFμp
  have hR : 0<R := integral_positive_of_ae ν hν0 F hFν hFνp
  have hμa : ∀ᵐ y ∂μ,|y-x|≤D := hμS.mono fun y hy=>abs_le.mpr ⟨by linarith [hy.1,hx.2],by linarith [hy.2]⟩
  have hνa : ∀ᵐ y ∂ν,|y-x|≤D := hνT.mono fun y hy=>abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2,hx.1]⟩
  obtain ⟨c,k,hc,hL',hR'⟩:=match_exp_at μ ν x D δ hδ hD.le hμa hνa
    (hμS.mono fun y hy=>hy.2) (hνT.mono fun y hy=>hy.1) hμm hνm L R hL hR
  let G := H c k x
  change (∫ y,G y ∂μ)=L at hL'
  change (∫ y,G y ∂ν)=R at hR'
  have hGcont : Continuous G := H_cont c k x
  have hGμ : Integrable G μ := (weightMeasure_integrable_iff S hS _ G hBw.measurable hnS).2
    ((hBw.mul hGcont).continuousOn.integrableOn_compact isCompact_Icc)
  have hGν : Integrable G ν := (weightMeasure_integrable_iff T hT _ G hBqw.measurable hnT).2
    ((hBqw.mul hGcont).continuousOn.integrableOn_compact isCompact_Icc)
  let d (y:ℝ) := F y-G y
  have hdμ : Integrable d μ := hFμ.sub hGμ
  have hdν : Integrable d ν := hFν.sub hGν
  have hzμ : ∫ y,d y ∂μ=0 := by dsimp [d]; rw [integral_sub hFμ hGμ,hL']; simp [L]
  have hzν : ∫ y,d y ∂ν=0 := by dsimp [d]; rw [integral_sub hFν hGν,hR']; simp [R]
  let Q (y:ℝ) := Ap p y/B D y
  let W (y:ℝ) := A y/Bq q D y
  have hQ : MonotoneOn Q S := (left_ratio_mono D p hp hp1).mono (fun y hy=>hy.1)
  have hW : MonotoneOn W T := (right_ratio_mono D q hq hq1).mono (fun y hy=>hy.2)
  have hAp : Continuous (Ap p) := by unfold Ap A; fun_prop
  have hA : Continuous A := by unfold A; fun_prop
  have hdS : IntegrableOn d S := hFS.sub (hGcont.continuousOn.integrableOn_compact isCompact_Icc)
  have hdT : IntegrableOn d T := hFT.sub (hGcont.continuousOn.integrableOn_compact isCompact_Icc)
  have hqint : Integrable (fun y=>Q y*d y) μ := by
    apply (weightMeasure_integrable_iff S hS _ _ hBw.measurable hnS).2
    apply (weight_mul_integrable 0 x _ d hAp hdS).congr
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) hS] with y hy
    dsimp [Q]
    field_simp [ne_of_gt (Real.exp_pos (D-y)),B]
  have hwint : Integrable (fun y=>W y*d y) ν := by
    apply (weightMeasure_integrable_iff T hT _ _ hBqw.measurable hnT).2
    apply (weight_mul_integrable x D _ d hA hdT).congr
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) hT] with y hy
    dsimp [W]
    field_simp [(Bq_pos q D y hq hq1 hy.2).ne']
  have hconv : Convex ℝ {y|0≤d y} := H_convex_superlevel F hFnn hLC c k x hc
  obtain ⟨hql,hwr⟩:=two_side_crossing_sets μ ν x S T
    (fun y hy=>hy.2) (fun y hy=>hy.1) hμS hνT hμ0 hν0 d Q W
    hdμ hdν hqint hwint hzμ hzν hconv hQ hW
  have hqeq : (∫ y,Q y*d y ∂μ)=∫ y in S,Ap p y*d y := by
    rw [weightMeasure_integral S hS _ _ hBw.measurable hnS]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) hS] with y hy
    dsimp [Q]
    field_simp [ne_of_gt (Real.exp_pos (D-y)),B]
  have hweq : (∫ y,W y*d y ∂ν)=∫ y in T,A y*d y := by
    rw [weightMeasure_integral T hT _ _ hBqw.measurable hnT]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) hT] with y hy
    dsimp [W]
    field_simp [(Bq_pos q D y hq hq1 hy.2).ne']
  rw [hqeq] at hql
  rw [hweq] at hwr
  have hfAp := weight_mul_integrable 0 x _ F hAp hFS
  have hgAp : IntegrableOn (fun y=>Ap p y*G y) S := (hAp.mul hGcont).continuousOn.integrableOn_compact isCompact_Icc
  have hfA := weight_mul_integrable x D _ F hA hFT
  have hgA : IntegrableOn (fun y=>A y*G y) T := (hA.mul hGcont).continuousOn.integrableOn_compact isCompact_Icc
  simp only [d,mul_sub] at hql hwr
  rw [integral_sub hfAp hgAp] at hql
  rw [integral_sub hfA hgA] at hwr
  refine ⟨c,k,hc,?_,?_,by linarith,by linarith⟩
  · rw [←weightMeasure_integral S hS _ _ hBw.measurable hnS,
      ←weightMeasure_integral S hS _ _ hBw.measurable hnS]
    exact hL'
  · rw [←weightMeasure_integral T hT _ _ hBqw.measurable hnT,
      ←weightMeasure_integral T hT _ _ hBqw.measurable hnT]
    exact hR'

#print axioms H_match_compare
end ReverseRogozin.Heterogeneous
