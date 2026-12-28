module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open MeasureTheory Set ENNReal
open scoped ENNReal
namespace HardyStripArea
noncomputable section

def strip (a b c w : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (-1:ℝ) 1 ∧ z.2 ∈ Icc (-1:ℝ) 1 ∧ |a*z.1+b*z.2-c| ≤ w}

theorem strip_measurable (a b c w : ℝ) : MeasurableSet (strip a b c w) := by
  have h1 : MeasurableSet {z : ℝ×ℝ | z.1 ∈ Icc (-1:ℝ) 1} :=
    measurable_fst measurableSet_Icc
  have h2 : MeasurableSet {z : ℝ×ℝ | z.2 ∈ Icc (-1:ℝ) 1} :=
    measurable_snd measurableSet_Icc
  have h3 : MeasurableSet {z : ℝ×ℝ | |a*z.1+b*z.2-c|≤w} :=
    (measurableSet_le (by fun_prop) measurable_const)
  exact h1.inter (h2.inter h3)

/-- A strip has a y-section of length at most 4w if |b|≥1/2. -/
theorem vertical_section_bound (a b c w x : ℝ) (_hw : 0 ≤ w) (hb : 1/2 ≤ |b|) :
    volume (Prod.mk x ⁻¹' strip a b c w) ≤
      (if x ∈ Icc (-1:ℝ) 1 then ENNReal.ofReal (4*w) else 0) := by
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · rw [ite_eq_left hx]
    have hb0 : b ≠ 0 := by intro h; rw [h,abs_zero] at hb; linarith
    let m := (c-a*x)/b
    have hsub : Prod.mk x ⁻¹' strip a b c w ⊆ Icc (m-2*w) (m+2*w) := by
      intro y hy
      have hy' : |a*x+b*y-c|≤w := hy.2.2
      have heq : b*(y-m)=a*x+b*y-c := by dsimp [m]; field_simp; ring
      rw [← heq, abs_mul] at hy'
      have h := mul_le_mul_of_nonneg_right hb (abs_nonneg (y-m))
      have hdist : |y-m| ≤ 2*w := by linarith
      exact ⟨by linarith [neg_abs_le (y-m)],by linarith [le_abs_self (y-m)]⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; linarith)
  · rw [ite_eq_right hx]
    have hempty : Prod.mk x ⁻¹' strip a b c w = ∅ := by
      ext y
      constructor
      · intro hy
        exact (hx hy.1).elim
      · simp
    rw [hempty,measure_empty]

theorem strip_area_of_b (a b c w : ℝ) (hw : 0≤w) (hb : 1/2 ≤ |b|) :
    volume (strip a b c w) ≤ ENNReal.ofReal (8*w) := by
  change (volume.prod volume) (strip a b c w) ≤ _
  rw [Measure.prod_apply (strip_measurable a b c w)]
  calc
    _ ≤ ∫⁻ x : ℝ, (Icc (-1:ℝ) 1).indicator (fun _ => ENNReal.ofReal (4*w)) x := by
      apply lintegral_mono
      intro x
      simpa only [Set.indicator] using vertical_section_bound a b c w x hw hb
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
      apply congrArg ENNReal.ofReal
      ring

/-- Symmetry deals with either large coefficient of a unit normal. -/
theorem strip_area (a b c w : ℝ) (hw : 0≤w) (hn : a^2+b^2=1) :
    volume (strip a b c w) ≤ ENNReal.ofReal (8*w) := by
  by_cases hb : 1/2 ≤ |b|
  · exact strip_area_of_b a b c w hw hb
  · have ha : 1/2 ≤ |a| := by
      by_contra! h
      have hb' : |b| < (1/2:ℝ) := lt_of_not_ge hb
      nlinarith [sq_abs a,sq_abs b,abs_nonneg a,abs_nonneg b]
    have hswap : Prod.swap ⁻¹' strip b a c w = strip a b c w := by
      ext z
      simp only [Set.mem_preimage,strip,Set.mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap]
      rw [add_comm (b*z.2) (a*z.1)]
      tauto
    rw [← hswap, ← Measure.map_apply measurable_swap (strip_measurable b a c w)]
    change (Measure.map Prod.swap (volume.prod volume)) (strip b a c w) ≤ _
    rw [Measure.prod_swap]
    exact strip_area_of_b b a c w hw ha

/-- Same strip bound on the actual two-coordinate horizontal Haar space. -/
theorem coordinate_strip_area (a b c w : ℝ) (hw : 0≤w) (hn : a^2+b^2=1) :
    volume {x : Fin 2 → ℝ | x 0 ∈ Icc (-1:ℝ) 1 ∧ x 1 ∈ Icc (-1:ℝ) 1 ∧
                   |a*x 0+b*x 1-c|≤w} ≤ ENNReal.ofReal (8*w) := by
  change volume (MeasurableEquiv.finTwoArrow ⁻¹' strip a b c w) ≤ _
  rw [(volume_preserving_finTwoArrow ℝ).measure_preimage (strip_measurable a b c w).nullMeasurableSet]
  exact strip_area a b c w hw hn

end
end HardyStripArea
#print axioms HardyStripArea.strip_measurable
#print axioms HardyStripArea.vertical_section_bound
#print axioms HardyStripArea.strip_area_of_b
#print axioms HardyStripArea.strip_area

#print axioms HardyStripArea.coordinate_strip_area

end AvkhadievHardyProblem8
