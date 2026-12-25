module

public import problems.fu_li_reverse_rogozin.lean.Weights
public import problems.fu_li_reverse_rogozin.lean.LogAffineSplit
public import problems.fu_li_reverse_rogozin.lean.RogozinCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set Filter
open scoped ENNReal NNReal

def H (c k x y:ℝ):ℝ := c*Real.exp (k*(y-x))

lemma H_cont (c k x:ℝ) : Continuous (H c k x) := by unfold H; fun_prop
lemma H_pos {c:ℝ} (hc:0<c) (k x y:ℝ) : 0<H c k x y := mul_pos hc (Real.exp_pos _)

lemma H_convex_superlevel (F:ℝ→ℝ) (hF:∀ y,0≤F y) (hLC:LogConcave F)
    (c k x:ℝ) (hc:0<c) : Convex ℝ {y | 0≤F y-H c k x y} := by
  intro u hu v hv a b ha hb hab
  change 0≤F u-H c k x u at hu
  change 0≤F v-H c k x v at hv
  change 0≤F (a*u+b*v)-H c k x (a*u+b*v)
  by_cases hb0:b=0
  · have ha1 : a=1 := by linarith
    simp [ha1,hb0,hu]
  by_cases ha0:a=0
  · have hb1 : b=1 := by linarith
    simp [ha0,hb1,hv]
  have hb' : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hb1 : b<1 := by have : 0<a := lt_of_le_of_ne ha (Ne.symm ha0); linarith
  have he : a=1-b := by linarith
  have h1 := hLC u v b hb' hb1
  rw [←he] at h1
  have h2 := mul_le_mul
    (Real.rpow_le_rpow (H_pos hc k x u).le (sub_nonneg.mp hu) ha)
    (Real.rpow_le_rpow (H_pos hc k x v).le (sub_nonneg.mp hv) hb)
    (Real.rpow_nonneg (H_pos hc k x v).le _) (Real.rpow_nonneg (hF u) _)
  have h3 : H c k x u ^ a * H c k x v ^ b = H c k x (a*u+b*v) := by
    unfold H
    rw [Real.mul_rpow hc.le (Real.exp_pos _).le,Real.mul_rpow hc.le (Real.exp_pos _).le]
    rw [←Real.exp_mul,←Real.exp_mul]
    rw [show c^a*Real.exp (k*(u-x)*a)*(c^b*Real.exp (k*(v-x)*b)) =
      (c^a*c^b)*(Real.exp (k*(u-x)*a)*Real.exp (k*(v-x)*b)) by ring]
    rw [←Real.rpow_add hc,hab,Real.rpow_one,←Real.exp_add]
    congr 2
    linear_combination (-k*x)*hab
  exact sub_nonneg.mpr (h3 ▸ h2.trans h1)

lemma weightMeasure_mass_pos (s T:Set ℝ) (w:ℝ→ℝ) (hw:Continuous w)
    (a b:ℝ) (hab:a<b) (hsub:Icc a b⊆s) (hsubT:Icc a b⊆T)
    (hwpos:∀ y∈Icc a b,0<w y) [IsFiniteMeasure (weightMeasure s w)] :
    0<(weightMeasure s w).real T := by
  have hsub0 : Icc a b⊆s∩T:=fun y hy=>⟨hsub hy,hsubT hy⟩
  have hk : IsCompact (Icc a b) := isCompact_Icc
  obtain ⟨z,hz,hmin⟩:=hk.exists_isMinOn (nonempty_Icc.mpr hab.le) hw.continuousOn
  have hc:=hwpos z hz
  have hd : (weightMeasure s w) (Icc a b) ≥ ENNReal.ofReal (w z)*(volume (Icc a b)) := by
    unfold weightMeasure
    rw [withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hsub,←setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc] with y hy
    exact ENNReal.ofReal_le_ofReal (hmin hy)
  have hp : 0<(weightMeasure s w) (Icc a b) := by
    apply lt_of_lt_of_le _ hd
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
  have hpT := hp.trans_le (measure_mono hsubT)
  exact ENNReal.toReal_pos hpT.ne' (measure_ne_top _ _)

lemma weight_mul_integrable (a b:ℝ) (w f:ℝ→ℝ) (hw:Continuous w)
    (hf:IntegrableOn f (Icc a b)) : IntegrableOn (fun y=>w y*f y) (Icc a b) := by
  have hB := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨M,hM⟩:=hB
  apply Integrable.bdd_mul hf (by fun_prop)
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc] with y hy
  exact hM y hy

lemma leftMeasure_pos (D x δ:ℝ) (_hx:0<x) (hδ:0<δ) (hδx:δ<x)
    : 0<(weightMeasure (Icc 0 x) (B D)).real (Iic (x-δ)) := by
  let := weightMeasure_finite 0 x (B D) (by unfold B; fun_prop)
  exact weightMeasure_mass_pos _ _ (B D) (by unfold B; fun_prop)
    0 (x-δ) (by linarith) (fun y hy=>⟨hy.1,by linarith [hy.2]⟩)
    (fun y hy=>hy.2) (fun y _=>Real.exp_pos _)

lemma rightMeasure_pos (D q x δ:ℝ) (hq:0<q) (hq1:q<1) (_hx:x<D) (hδ:0<δ)
    (hδx:δ<D-x) : 0<(weightMeasure (Icc x D) (Bq q D)).real (Ici (x+δ)) := by
  let := weightMeasure_finite x D (Bq q D) (by unfold Bq B; fun_prop)
  exact weightMeasure_mass_pos _ _ (Bq q D) (by unfold Bq B; fun_prop)
    (x+δ) D (by linarith) (fun y hy=>⟨by linarith [hy.1],hy.2⟩)
    (fun y hy=>hy.1) (fun y hy=>Bq_pos q D y hq hq1 hy.2)

#print axioms H_convex_superlevel
#print axioms weightMeasure_mass_pos
end ReverseRogozin.Heterogeneous
