module

public import problems.fu_li_reverse_rogozin.lean.MassExponential
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory Set Metric
open scoped ENNReal

/-- A measure dominated by a constant times Lebesgue measure has a density
bounded by that constant at every point where the chosen density is continuous. -/
theorem density_domination_continuous {f:ℝ→ℝ} {C:ℝ} (hC:0≤C)
    (hf:Continuous f) (hdom:densityMeasure f≤ENNReal.ofReal C • volume) :
    ∀ x, f x≤C := by
  intro x
  by_contra! h
  let t:ℝ:=(f x+C)/2
  have ht:C<t:=by dsimp [t]; linarith
  have ht':t<f x:=by dsimp [t]; linarith
  have hopen:IsOpen {y:ℝ | t<f y}:=isOpen_lt continuous_const hf
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hopen x ht'
  let B:=ball x ε
  have hn : (volume:Measure ℝ) B≠0 := (measure_ball_pos _ _ hε).ne'
  have hfin : (volume:Measure ℝ) B≠⊤ := measure_ball_lt_top.ne
  have H := hdom B
  rw [densityMeasure,withDensity_apply _ measurableSet_ball,smul_apply,smul_eq_mul] at H
  have H' : ENNReal.ofReal t*volume B ≤ ∫⁻ y in B, ENNReal.ofReal (f y) := by
    rw [←setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_ball] with y hy
    exact ENNReal.ofReal_le_ofReal (hball hy).le
  have hT : ENNReal.ofReal C < ENNReal.ofReal t := (ENNReal.ofReal_lt_ofReal_iff (hC.trans_lt ht)).mpr ht
  exact (not_lt_of_ge (H'.trans H)) (by simpa only [mul_comm] using ENNReal.mul_lt_mul_right hn hfin hT)

/-- The converse uses monotonicity of the density measure. -/
theorem density_domination_of_bound {f:ℝ→ℝ} {C:ℝ} (h:∀ x,f x≤C) :
    densityMeasure f≤ENNReal.ofReal C • volume := by
  rw [←withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x=>ENNReal.ofReal_le_ofReal (h x))

end ReverseRogozin
#print axioms ReverseRogozin.density_domination_continuous
