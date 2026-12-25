module

public import problems.fu_li_reverse_rogozin.lean.DensityDominationLC
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology

/-- The nonzero support interval of a nonnegative log-concave function. -/
def posSupport (f:ℝ→ℝ) : Set ℝ := {x | 0<f x}

theorem posSupport_convex {f:ℝ→ℝ} (hLC:LogConcave f) :
    Convex ℝ (posSupport f) := by
  intro x hx y hy a b ha hb hab
  change 0<f x at hx
  change 0<f y at hy
  change 0<f (a*x+b*y)
  by_cases ha0:a=0
  · have hb1:b=1 := by linarith
    simp [ha0,hb1,hy]
  by_cases hb0:b=0
  · have ha1:a=1 := by linarith
    simp [hb0,ha1,hx]
  have hb' : 0<b:=lt_of_le_of_ne hb (Ne.symm hb0)
  have hb1 : b<1:=by linarith [lt_of_le_of_ne ha (Ne.symm ha0)]
  have he:a=1-b:=by linarith
  rw [he]
  exact (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)).trans_le (hLC x y b hb' hb1)

theorem log_concave_on {f:ℝ→ℝ} (hLC:LogConcave f) :
    ConcaveOn ℝ (posSupport f) (fun x=>Real.log (f x)) := by
  refine ⟨posSupport_convex hLC,?_⟩
  intro x hx y hy a b ha hb hab
  change 0<f x at hx
  change 0<f y at hy
  change a*Real.log (f x)+b*Real.log (f y)≤Real.log (f (a*x+b*y))
  by_cases ha0:a=0
  · have hb1:b=1 := by linarith
    simp [ha0,hb1]
  by_cases hb0:b=0
  · have ha1:a=1 := by linarith
    simp [hb0,ha1]
  have hb' : 0<b:=lt_of_le_of_ne hb (Ne.symm hb0)
  have hb1 : b<1:=by linarith [lt_of_le_of_ne ha (Ne.symm ha0)]
  have he:a=1-b:=by linarith
  rw [he]
  have H := hLC x y b hb' hb1
  have hp := mul_pos (Real.rpow_pos_of_pos hx (1-b)) (Real.rpow_pos_of_pos hy b)
  have Hlog := Real.log_le_log hp H
  rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.log_rpow hx,Real.log_rpow hy] at Hlog
  exact Hlog

theorem lc_continuous_interior {f:ℝ→ℝ} (hLC:LogConcave f) :
    ContinuousOn f (interior (posSupport f)) := by
  have H := Real.continuous_exp.comp_continuousOn (log_concave_on hLC).continuousOn_interior
  exact H.congr (fun x hx=> (Real.exp_log (show 0<f x from interior_subset hx)).symm)

theorem density_interior_univ {f:ℝ→ℝ} (hf:Measurable f) (hn:∀x,0≤f x)
    (hi:Integrable f) (h1:∫ x,f x=1) (hLC:LogConcave f) :
    densityMeasure f (interior (posSupport f))=1 := by
  let μ:=densityMeasure f
  let _ := density_probability hi hn h1
  let s:=posSupport f
  have hs:MeasurableSet s := measurableSet_lt measurable_const hf
  have hC:=posSupport_convex hLC
  have hnull : volume (frontier s)=0 := hC.addHaar_frontier volume
  have hdiff : μ (s\interior s)=0 := by
    have H : μ ≪ volume := withDensity_absolutelyContinuous _ _
    apply H
    exact measure_mono_null (show s\interior s ⊆ frontier s from fun x hx=>⟨subset_closure hx.1,hx.2⟩) hnull
  have hcomp : μ sᶜ=0 := by
    change volume.withDensity _ sᶜ=0
    rw [withDensity_apply _ hs.compl]
    rw [setLIntegral_congr_fun (g:=fun _=>0) hs.compl]
    · simp
    · intro x hx
      exact ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx)
  have H := calc
    μ (interior s) + μ (s\interior s) = μ s := by
      rw [←measure_union (disjoint_sdiff_right) (hs.diff isOpen_interior.measurableSet)]
      congr 1
      ext x
      simp only [mem_union,mem_sdiff]
      constructor
      · rintro (h|h); exact interior_subset h; exact h.1
      · intro h; by_cases hI:x∈interior s
        · exact Or.inl hI
        · exact Or.inr ⟨h,hI⟩
    _ = 1 := by
      have hh := measure_add_measure_compl hs (μ:=μ)
      rw [hcomp,add_zero,measure_univ] at hh
      exact hh
  rw [hdiff,add_zero] at H
  exact H

/-- Truncating to a compact interval within the positive support gives an actual
ModeDensity representative after normalizing. -/
theorem compact_interval_mode {f:ℝ→ℝ} (hf:Measurable f) (hn:∀x,0≤f x)
    (hi:Integrable f) (hLC:LogConcave f) {l r:ℝ} (hlr:l≤r)
    (hI:Icc l r⊆interior (posSupport f))
    (hα:0<∫ x in Icc l r,f x) :
    ∃ d:ModeDensity, d.f = fun x=>(Icc l r).indicator f x/(∫ y in Icc l r,f y) := by
  let α:=∫ y in Icc l r,f y
  let g:ℝ→ℝ:=fun x=>(Icc l r).indicator f x/α
  have ig:Integrable g := (hi.integrableOn.integrable_indicator measurableSet_Icc).div_const _
  have mg:Measurable g := (hf.indicator measurableSet_Icc).div_const _
  have ng(x:ℝ):0≤g x:=div_nonneg (indicator_nonneg (fun _ _=>hn _) x) hα.le
  have h1:∫x,g x=1 := by unfold g; rw [integral_div,integral_indicator measurableSet_Icc]; exact div_self hα.ne'
  have glc:LogConcave g := by
    intro x y t ht ht1
    by_cases hx:x∈Icc l r <;> by_cases hy:y∈Icc l r
    · have hxy:(1-t)*x+t*y∈Icc l r := (convex_Icc l r) hx hy (sub_nonneg.mpr ht1.le) ht.le (by ring)
      unfold g
      rw [indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem hxy,
        Real.div_rpow (hn _) hα.le,Real.div_rpow (hn _) hα.le,div_mul_div_comm,
        ←Real.rpow_add hα,show 1-t+t=1 by ring,Real.rpow_one]
      exact div_le_div_of_nonneg_right (hLC x y t ht ht1) hα.le
    · have hzg : g y=0 := by simp [g,hy]
      rw [hzg,Real.zero_rpow ht.ne',mul_zero]
      exact ng _
    · have hzg : g x=0 := by simp [g,hx]
      rw [hzg,Real.zero_rpow (sub_pos.mpr ht1).ne',zero_mul]
      exact ng _
    · have hzg : g x=0 := by simp [g,hx]
      rw [hzg,Real.zero_rpow (sub_pos.mpr ht1).ne',zero_mul]
      exact ng _
  have hcont:ContinuousOn f (Icc l r):=(lc_continuous_interior hLC).mono hI
  obtain ⟨m,hm,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hcont
  have hmode (x:ℝ):g x≤g m := by
    by_cases hx:x∈Icc l r
    · unfold g; rw [indicator_of_mem hx,indicator_of_mem hm]
      exact div_le_div_of_nonneg_right (hmax hx) hα.le
    · unfold g; rw [indicator_of_notMem hx,zero_div]; exact ng _
  exact ⟨⟨g,ig,mg,ng,h1,glc,m,hmode⟩,rfl⟩

end ReverseRogozin
#print axioms ReverseRogozin.lc_continuous_interior
#print axioms ReverseRogozin.compact_interval_mode
