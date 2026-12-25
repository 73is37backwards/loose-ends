module

public import problems.fu_li_reverse_rogozin.lean.TransferMatching
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set intervalIntegral Filter
open scoped ENNReal NNReal Topology

def LA (p y:ℝ):ℝ := Real.exp (y/p)/p
def RB (q D y:ℝ):ℝ := Real.exp ((D-y)/q)/q

lemma LA_cont (p:ℝ):Continuous (LA p) := by unfold LA; fun_prop
lemma RB_cont (q D:ℝ):Continuous (RB q D) := by unfold RB; fun_prop

lemma integral_Icc_split (f:ℝ→ℝ) {a b c:ℝ} (hab:a≤b) (hbc:b≤c)
    (hi:IntegrableOn f (Icc a c)) :
    (∫ y in Icc a c,f y)=(∫ y in Icc a b,f y)+(∫ y in Icc b c,f y) := by
  simp only [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hab.trans hbc),
    ←intervalIntegral.integral_of_le hab,←intervalIntegral.integral_of_le hbc]
  symm
  apply intervalIntegral.integral_add_adjacent_intervals
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hi.mono_set (Icc_subset_Icc le_rfl hbc)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc]
    exact hi.mono_set (Icc_subset_Icc hab le_rfl)

lemma split_fail_left (F:ℝ→ℝ) (p D x:ℝ) (hx:x∈Icc 0 D)
    (hFi:IntegrableOn F (Icc 0 D)) :
    ((∫ y in Icc 0 x, LA p y*F y)<∫ y in Icc 0 D,A y*F y) ↔
      ((∫ y in Icc 0 x, Ap p y*F y)<∫ y in Icc x D,A y*F y) := by
  have hAi : IntegrableOn (fun y=>A y*F y) (Icc 0 D) :=
    weight_mul_integrable _ _ _ _ (by unfold A; fun_prop) hFi
  have hLi : IntegrableOn (fun y=>LA p y*F y) (Icc 0 D) :=
    weight_mul_integrable _ _ _ _ (LA_cont p) hFi
  have eq := integral_Icc_split (fun y=>A y*F y) hx.1 hx.2 hAi
  have he : (∫ y in Icc 0 x, Ap p y*F y)=
      (∫ y in Icc 0 x, LA p y*F y)-(∫ y in Icc 0 x,A y*F y) := by
    simp only [Ap,LA,sub_mul]
    exact integral_sub (hLi.mono_set (Icc_subset_Icc le_rfl hx.2)) (hAi.mono_set (Icc_subset_Icc le_rfl hx.2))
  rw [eq,he]
  constructor <;> intro H <;> linarith

lemma split_fail_right (F:ℝ→ℝ) (q D x:ℝ) (hx:x∈Icc 0 D)
    (hFi:IntegrableOn F (Icc 0 D)) :
    ((∫ y in Icc x D, RB q D y*F y)<∫ y in Icc 0 D,B D y*F y) ↔
      ((∫ y in Icc x D, Bq q D y*F y)<∫ y in Icc 0 x,B D y*F y) := by
  have hAi : IntegrableOn (fun y=>B D y*F y) (Icc 0 D) :=
    weight_mul_integrable _ _ _ _ (by unfold B; fun_prop) hFi
  have hLi : IntegrableOn (fun y=>RB q D y*F y) (Icc 0 D) :=
    weight_mul_integrable _ _ _ _ (RB_cont q D) hFi
  have eq := integral_Icc_split (fun y=>B D y*F y) hx.1 hx.2 hAi
  have he : (∫ y in Icc x D, Bq q D y*F y)=
      (∫ y in Icc x D, RB q D y*F y)-(∫ y in Icc x D,B D y*F y) := by
    simp only [Bq,RB,sub_mul]
    exact integral_sub (hLi.mono_set (Icc_subset_Icc hx.1 le_rfl)) (hAi.mono_set (Icc_subset_Icc hx.1 le_rfl))
  rw [eq,he]
  constructor <;> intro H <;> linarith

/-- Monotonicity of an integral of a nonnegative integrand on nested intervals. -/
lemma integral_Icc_mono (f:ℝ→ℝ) (hfn:∀ y,0≤f y) {a b c d:ℝ}
    (hsub:Icc a b⊆Icc c d) (hi:IntegrableOn f (Icc c d)) :
    (∫ y in Icc a b,f y)≤∫ y in Icc c d,f y := by
  apply setIntegral_mono_set hi (ae_of_all _ hfn) (Eventually.of_forall hsub)

lemma logAffine_split_Icc (c k x p q D:ℝ) (hc:0<c)
    (hp:0<p) (hq:0<q) (hpq:p+q=1) (hD:0<D) :
    ∃ z∈Ioo 0 D,
      (∫ y in Icc 0 D,A y*H c k x y)≤(∫ y in Icc 0 z,LA p y*H c k x y) ∧
      (∫ y in Icc 0 D,B D y*H c k x y)≤(∫ y in Icc z D,RB q D y*H c k x y) := by
  let w := c*Real.exp (-k*x)
  have he (y:ℝ) : H c k x y=w*Real.exp (k*y) := by
    unfold H w
    rw [mul_assoc,←Real.exp_add]
    congr 2; ring
  obtain ⟨z,hz,h1,h2⟩:=logAffine_weighted_split w k p q D (mul_nonneg hc.le (Real.exp_pos _).le) hp hq hpq hD
  simp only [integral_of_le hD.le,integral_of_le hz.1.le,integral_of_le hz.2.le,←integral_Icc_eq_integral_Ioc] at h1 h2
  refine ⟨z,hz,?_,?_⟩
  · convert h1 using 1
    · simp [A,he]
    · rw [←MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      exact Eventually.of_forall fun y=>by change LA p y*H c k x y = 1/p*(Real.exp (y/p)*(w*Real.exp (k*y))); rw [he]; unfold LA; ring
  · convert h2 using 1
    · simp [B,he]
    · rw [←MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      exact Eventually.of_forall fun y=>by change RB q D y*H c k x y = 1/q*(Real.exp ((D-y)/q)*(w*Real.exp (k*y))); rw [he]; unfold RB; ring

lemma no_both_fail (F:ℝ→ℝ) (D p q x:ℝ)
    (hD:0<D) (hp:0<p) (hq:0<q) (hpq:p+q=1) (hx:x∈Ioo 0 D)
    (hFnn:∀ y,0≤F y) (hFpos:∀ y∈Ioo 0 D,0<F y) (hLC:LogConcave F)
    (hFi:IntegrableOn F (Icc 0 D)) :
    ¬ ((∫ y in Icc 0 x, LA p y*F y)<∫ y in Icc 0 D,A y*F y) ∨
    ¬ ((∫ y in Icc x D, RB q D y*F y)<∫ y in Icc 0 D,B D y*F y) := by
  by_contra! h
  have hL := (split_fail_left F p D x ⟨hx.1.le,hx.2.le⟩ hFi).mp h.1
  have hR := (split_fail_right F q D x ⟨hx.1.le,hx.2.le⟩ hFi).mp h.2
  obtain ⟨c,k,hc,hB,hBq,hAp,hA⟩:=H_match_compare F D p q x hD hp hq hpq hx hFnn hFpos hLC hFi
  let G := H c k x
  have hGi : IntegrableOn G (Icc 0 D) := (H_cont c k x).continuousOn.integrableOn_compact isCompact_Icc
  have hLG : (∫ y in Icc 0 x, Ap p y*G y)<∫ y in Icc x D,A y*G y := hAp.trans_lt (hL.trans_le hA)
  have hRG : (∫ y in Icc x D, Bq q D y*G y)<∫ y in Icc 0 x,B D y*G y := by
    rw [hB,hBq]; exact hR
  have hLG' := (split_fail_left G p D x ⟨hx.1.le,hx.2.le⟩ hGi).mpr hLG
  have hRG' := (split_fail_right G q D x ⟨hx.1.le,hx.2.le⟩ hGi).mpr hRG
  obtain ⟨z,hz,hzL,hzR⟩:=logAffine_split_Icc c k x p q D hc hp hq hpq hD
  by_cases hh:z≤x
  · have hin : IntegrableOn (fun y=>LA p y*G y) (Icc 0 x) :=
      ((LA_cont p).mul (H_cont c k x)).continuousOn.integrableOn_compact isCompact_Icc
    have H := integral_Icc_mono (fun y=>LA p y*G y)
      (fun y=>mul_nonneg (div_nonneg (Real.exp_pos _).le hp.le) (H_pos hc k x y).le)
      (Icc_subset_Icc le_rfl hh) hin
    exact (not_lt_of_ge (hzL.trans H)) hLG'
  · have hin : IntegrableOn (fun y=>RB q D y*G y) (Icc x D) :=
      ((RB_cont q D).mul (H_cont c k x)).continuousOn.integrableOn_compact isCompact_Icc
    have H := integral_Icc_mono (fun y=>RB q D y*G y)
      (fun y=>mul_nonneg (div_nonneg (Real.exp_pos _).le hq.le) (H_pos hc k x y).le)
      (Icc_subset_Icc (le_of_not_ge hh) le_rfl) hin
    exact (not_lt_of_ge (hzR.trans H)) hRG'

set_option maxHeartbeats 1500000 in
/-- The weighted split for general log-concave profiles. -/
theorem weighted_split (F:ℝ→ℝ) (D p q:ℝ)
    (hD:0<D) (hp:0<p) (hq:0<q) (hpq:p+q=1)
    (_hFmeas:Measurable F) (hFint:IntegrableOn F (Icc 0 D))
    (hFnn:∀ y,0≤F y) (hFpos:∀ y∈Ioo 0 D,0<F y) (hLC:LogConcave F) :
    ∃ x∈Ioo 0 D,
      (∫ y in Icc 0 D,Real.exp y*F y) ≤ (∫ y in Icc 0 x,Real.exp (y/p)/p*F y) ∧
      (∫ y in Icc 0 D,Real.exp (D-y)*F y) ≤ (∫ y in Icc x D,Real.exp ((D-y)/q)/q*F y) := by
  let lf (x:ℝ):=∫ y in (0:ℝ)..x,LA p y*F y
  let rf (x:ℝ):=∫ y in x..D,RB q D y*F y
  let L:=∫ y in (0:ℝ)..D,A y*F y
  let R:=∫ y in (0:ℝ)..D,B D y*F y
  have hLi := weight_mul_integrable 0 D _ F (LA_cont p) hFint
  have hRi := weight_mul_integrable 0 D _ F (RB_cont q D) hFint
  have hAi := weight_mul_integrable 0 D A F (by unfold A; fun_prop) hFint
  have hBi := weight_mul_integrable 0 D (B D) F (by unfold B; fun_prop) hFint
  have hfcont : ContinuousOn lf (Icc 0 D) := by
    have H := continuousOn_primitive_interval (μ:=volume) (a:=0) (b:=D) (f:=fun y=>LA p y*F y)
    rw [uIcc_of_le hD.le] at H
    exact H hLi
  have hgcont : ContinuousOn rf (Icc 0 D) := by
    have H := continuousOn_primitive_interval_left (μ:=volume) (a:=0) (b:=D) (f:=fun y=>RB q D y*F y)
    rw [uIcc_of_le hD.le] at H
    exact H hRi
  have lfStrict : StrictMonoOn lf (Icc 0 D) := by
    intro u hu v hv huv
    have hi : IntervalIntegrable (fun y=>LA p y*F y) volume u v := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv.le]
      exact hLi.mono_set (Icc_subset_Icc hu.1 hv.2)
    have hpos : 0<∫ y in u..v,LA p y*F y :=
      intervalIntegral_pos_of_pos_on hi (fun y hy=>mul_pos (div_pos (Real.exp_pos _) hp)
        (hFpos y ⟨hu.1.trans_lt hy.1,hy.2.trans_le hv.2⟩)) huv
    have h0u : IntervalIntegrable (fun y=>LA p y*F y) volume 0 u := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.1]
      exact hLi.mono_set (Icc_subset_Icc le_rfl hu.2)
    have he := integral_add_adjacent_intervals h0u hi
    change lf u < lf v
    dsimp [lf]
    linarith
  have hLpos : 0<L := intervalIntegral_pos_of_pos_on (by rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hD.le])
    (fun y hy=>mul_pos (Real.exp_pos _) (hFpos y hy)) hD
  have hLmax : L<lf D := by
    have hp1 : p<1 := by linarith
    have hAp_i := weight_mul_integrable 0 D (Ap p) F (by unfold Ap A; fun_prop) hFint
    have H : 0<∫ y in (0:ℝ)..D,Ap p y*F y :=
      intervalIntegral_pos_of_pos_on
        (by rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hD.le])
        (fun y hy=>mul_pos (Ap_pos p y hp hp1 hy.1.le) (hFpos y hy)) hD
    simp only [Ap,sub_mul] at H
    change 0<∫ y in (0:ℝ)..D,LA p y*F y-A y*F y at H
    rw [intervalIntegral.integral_sub
      (show IntervalIntegrable (fun y=>LA p y*F y) volume 0 D by rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hD.le])
      (show IntervalIntegrable (fun y=>A y*F y) volume 0 D by rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hD.le])] at H
    exact sub_pos.mp H
  have hLf0 : lf 0=0 := by simp [lf]
  have hmem : L∈Icc (lf 0) (lf D) := ⟨by linarith,hLmax.le⟩
  obtain ⟨x,hx,hxL⟩:=intermediate_value_Icc hD.le hfcont hmem
  have hx' : x∈Ioo 0 D := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · intro he
      rw [←he,hLf0] at hxL
      linarith
    · intro he
      rw [he] at hxL
      linarith
  have hRx : R≤rf x := by
    by_contra! hbad
    have hc := (Metric.continuousWithinAt_iff.mp (hgcont x hx)) ((R-rf x)/2) (by linarith)
    obtain ⟨ε,hε,hclose⟩:=hc
    let y := x-min (x/2) (ε/2)
    have hmin : 0<min (x/2) (ε/2) := lt_min (by linarith [hx'.1]) (by positivity)
    have hyn : 0<y := by dsimp [y]; linarith [min_le_left (x/2) (ε/2),hx'.1]
    have hyx : y<x := by dsimp [y]; linarith
    have hyD : y<D := hyx.trans hx'.2
    have hy : y∈Icc 0 D := ⟨hyn.le,hyD.le⟩
    have hd : dist y x<ε := by
      rw [Real.dist_eq]
      dsimp [y]
      rw [show x-min (x/2) (ε/2)-x= -(min (x/2) (ε/2)) by ring,abs_neg,abs_of_pos hmin]
      linarith [min_le_right (x/2) (ε/2)]
    have H := hclose hy hd
    rw [Real.dist_eq,abs_lt] at H
    have hRy : rf y<R := by linarith [H.2]
    have hLy : lf y<L := (lfStrict hy hx hyx).trans_eq hxL
    have Hn := no_both_fail F D p q y hD hp hq hpq ⟨hyn,hyD⟩ hFnn hFpos hLC hFint
    have hLy' : (∫ t in Icc 0 y, LA p t*F t)<∫ t in Icc 0 D,A t*F t := by
      dsimp [lf,L] at hLy
      simpa only [integral_of_le hy.1,integral_of_le hD.le,←integral_Icc_eq_integral_Ioc] using hLy
    have hRy' : (∫ t in Icc y D,RB q D t*F t)<∫ t in Icc 0 D,B D t*F t := by
      dsimp [rf,R] at hRy
      simpa only [integral_of_le hy.2,integral_of_le hD.le,←integral_Icc_eq_integral_Ioc] using hRy
    exact Hn.elim (fun h=>h hLy') (fun h=>h hRy')
  refine ⟨x,hx',?_,?_⟩
  · have H : L≤lf x := hxL.ge
    dsimp [L,lf] at H
    simpa only [A,LA,integral_of_le hx.1,integral_of_le hD.le,←integral_Icc_eq_integral_Ioc] using H
  · dsimp [R,rf] at hRx
    simpa only [B,RB,integral_of_le hx.2,integral_of_le hD.le,←integral_Icc_eq_integral_Ioc] using hRx

#print axioms no_both_fail
#print axioms weighted_split
end ReverseRogozin.Heterogeneous
