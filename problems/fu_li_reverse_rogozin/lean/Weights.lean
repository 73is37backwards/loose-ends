module

public import problems.fu_li_reverse_rogozin.lean.MatchExponential
public import problems.fu_li_reverse_rogozin.lean.SingleCrossing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set Filter
open scoped ENNReal NNReal

def A (y:ℝ):ℝ := Real.exp y
def B (D y:ℝ):ℝ := Real.exp (D-y)
def Ap (p y:ℝ):ℝ := Real.exp (y/p)/p-A y
def Bq (q D y:ℝ):ℝ := Real.exp ((D-y)/q)/q-B D y

lemma Ap_factor (p y:ℝ) (hp:0<p) :
    Ap p y = A y*(Real.exp (y*(1/p-1))/p-1) := by
  unfold Ap A
  rw [show y/p = y+y*(1/p-1) by field_simp [hp.ne']; ring]
  rw [Real.exp_add]
  ring
lemma Bq_factor (q D y:ℝ) (hq:0<q) :
    Bq q D y = B D y*(Real.exp ((D-y)*(1/q-1))/q-1) := by
  unfold Bq B
  rw [show (D-y)/q = (D-y)+(D-y)*(1/q-1) by field_simp [hq.ne']; ring]
  rw [Real.exp_add]
  ring

lemma Ap_pos (p y:ℝ) (hp:0<p) (hp1:p<1) (hy:0≤y) : 0<Ap p y := by
  rw [Ap_factor p y hp]
  apply mul_pos (Real.exp_pos _)
  have hc : 0≤1/p-1 := by rw [sub_nonneg]; exact (le_div_iff₀ hp).2 (by linarith)
  have he : 1≤Real.exp (y*(1/p-1)) := by simpa using Real.exp_le_exp.mpr (mul_nonneg hy hc)
  apply sub_pos.mpr
  rw [lt_div_iff₀ hp]
  linarith

lemma Bq_pos (q D y:ℝ) (hq:0<q) (hq1:q<1) (hy:y≤D) : 0<Bq q D y := by
  change 0<Ap q (D-y)
  exact Ap_pos q (D-y) hq hq1 (sub_nonneg.mpr hy)

lemma left_ratio_mono (D p:ℝ) (hp:0<p) (hp1:p<1) :
    MonotoneOn (fun y=>Ap p y/B D y) (Ici 0) := by
  intro u hu v hv huv
  change Ap p u/B D u ≤ Ap p v/B D v
  rw [Ap_factor p u hp,Ap_factor p v hp]
  have H (y:ℝ) : A y*(Real.exp (y*(1/p-1))/p-1)/B D y =
      Real.exp (2*y-D)*(Real.exp (y*(1/p-1))/p-1) := by
    unfold A B
    rw [mul_div_right_comm,←Real.exp_sub]
    congr 2
    ring
  rw [H,H]
  have hc : 0≤1/p-1 := by rw [sub_nonneg]; exact (le_div_iff₀ hp).2 (by linarith)
  have h1 : Real.exp (2*u-D)≤Real.exp (2*v-D) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (u*(1/p-1))/p-1≤Real.exp (v*(1/p-1))/p-1 :=
    sub_le_sub_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right huv hc)) hp.le) _
  have h2u : 0≤Real.exp (u*(1/p-1))/p-1 := by
    have hh : 1≤Real.exp (u*(1/p-1)) := by simpa using Real.exp_le_exp.mpr (mul_nonneg hu hc)
    rw [sub_nonneg,le_div_iff₀ hp]
    linarith
  exact mul_le_mul h1 h2 h2u (Real.exp_pos _).le

lemma right_ratio_mono (D q:ℝ) (hq:0<q) (hq1:q<1) :
    MonotoneOn (fun y=>A y/Bq q D y) (Iic D) := by
  intro u hu v hv huv
  change A u/Bq q D u ≤ A v/Bq q D v
  rw [Bq_factor q D u hq,Bq_factor q D v hq]
  have H (y:ℝ) : A y/(B D y*(Real.exp ((D-y)*(1/q-1))/q-1)) =
      Real.exp (2*y-D)/(Real.exp ((D-y)*(1/q-1))/q-1) := by
    unfold A B
    rw [←div_div,←Real.exp_sub]
    congr 2
    ring
  rw [H,H]
  have hc : 0≤1/q-1 := by rw [sub_nonneg]; exact (le_div_iff₀ hq).2 (by linarith)
  have h1 : Real.exp (2*u-D)≤Real.exp (2*v-D) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp ((D-v)*(1/q-1))/q-1≤Real.exp ((D-u)*(1/q-1))/q-1 :=
    sub_le_sub_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub_left huv D) hc)) hq.le) _
  have h2v : 0<Real.exp ((D-v)*(1/q-1))/q-1 := by
    have hh : 1≤Real.exp ((D-v)*(1/q-1)) := by simpa using Real.exp_le_exp.mpr (mul_nonneg (sub_nonneg.mpr hv) hc)
    rw [sub_pos,lt_div_iff₀ hq]
    linarith
  exact div_le_div₀ (Real.exp_pos _).le h1 h2v h2

/-- A positive continuous weight on a compact interval, represented as a
finite measure, so the abstract matching and crossing lemmas apply. -/
def weightMeasure (s:Set ℝ) (w:ℝ→ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (fun y=>ENNReal.ofReal (w y))

lemma weightMeasure_integral (s:Set ℝ) (hs:MeasurableSet s) (w f:ℝ→ℝ)
    (hw:Measurable w) (hwn:∀ y∈s,0≤w y) :
    (∫ y,f y ∂weightMeasure s w) = ∫ y in s,w y*f y := by
  unfold weightMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with y hy
  rw [ENNReal.toReal_ofReal (hwn y hy),smul_eq_mul]

lemma weightMeasure_integrable_iff (s:Set ℝ) (hs:MeasurableSet s) (w f:ℝ→ℝ)
    (hw:Measurable w) (hwn:∀ y∈s,0≤w y) :
    Integrable f (weightMeasure s w) ↔ IntegrableOn (fun y=>w y*f y) s := by
  unfold weightMeasure IntegrableOn
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hs] with y hy
  rw [ENNReal.toReal_ofReal (hwn y hy),smul_eq_mul]

lemma weightMeasure_ae (s:Set ℝ) (hs:MeasurableSet s) (w:ℝ→ℝ) : ∀ᵐ y ∂weightMeasure s w, y∈s := by
  exact (ae_restrict_mem hs).filter_mono (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le

lemma weightMeasure_finite (a b:ℝ) (w:ℝ→ℝ) (hw:Continuous w) :
    IsFiniteMeasure (weightMeasure (Icc a b) w) := by
  apply isFiniteMeasure_withDensity
  have hi : IntegrableOn (fun y=>max (w y) 0) (Icc a b) :=
    (hw.max continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>le_max_right _ _)
  have hEq : (fun y=>ENNReal.ofReal (max (w y) 0))=(fun y=>ENNReal.ofReal (w y)) := by
    funext y
    simp
  rw [hEq] at he
  rw [←he]
  exact ENNReal.ofReal_ne_top

#print axioms left_ratio_mono
#print axioms right_ratio_mono
end ReverseRogozin.Heterogeneous
