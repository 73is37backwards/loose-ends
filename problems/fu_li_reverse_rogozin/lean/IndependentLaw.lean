module

public import problems.fu_li_reverse_rogozin.lean.GeneralLists
public import Mathlib.Probability.Independence.Basic

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal MeasureTheory BigOperators

variable {ι Ω : Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]

lemma list_sum_eq_finset_sum {G:Type*} [AddCommMonoid G] [DecidableEq ι]
    (f:ι→G) (L:List ι) (hL:L.Nodup) :
    (L.map f).sum=∑ i∈L.toFinset,f i := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hL.1),ih hL.2]

/-- A list of distinct indices in a mutually independent family has
convolution law for the sum, also in the empty/singleton cases. -/
theorem map_list_sum_independent (X:ι→Ω→ℝ) (hX:iIndepFun X P)
    (hm:∀ i,Measurable (X i)) (L:List ι) (hL:L.Nodup) :
    P.map (L.map X).sum=convolutionList (L.map fun i↦P.map (X i)) := by
  classical
  induction L with
  | nil =>
    simp [convolutionList,show (0:Ω→ℝ)=fun _↦0 from rfl]
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons,List.sum_cons,convolutionList]
    have hF : i ∉ L.toFinset := by simpa using hL.1
    have H := hX.indepFun_finsetSum_of_notMem hm hF
    rw [←list_sum_eq_finset_sum X L hL.2] at H
    have hS : Measurable (L.map X).sum := by
      rw [list_sum_eq_finset_sum X L hL.2]
      convert (Finset.measurable_sum L.toFinset fun i _↦hm i) using 1
      funext ω
      exact Finset.sum_apply _ _ _
    rw [H.symm.map_add_eq_map_conv_map (hm i) hS,ih hL.2]

/-- Source-level random-variable form of the convolution comparison, on
arbitrary probability spaces. Every corresponding exponential reference
law uses its own exact matched peak, not a common scale. -/
theorem independent_sum_of_convolution
    (sharp:∀ (L:List GeneralDensity),2≤L.length → ∀ {C:ℝ},0≤C →
      generalSumLaw L≤ENNReal.ofReal C • volume → generalExpLaw L≤ENNReal.ofReal C • volume)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q:Measure Ω'} [IsProbabilityMeasure Q]
    (X:ι→Ω→ℝ) (Z:ι→Ω'→ℝ) (D:ι→GeneralDensity)
    (hX:iIndepFun X P) (hZ:iIndepFun Z Q)
    (hmX:∀i,Measurable (X i)) (hmZ:∀ i,Measurable (Z i))
    (hXd:∀ i,P.map (X i)=densityMeasure (D i).f)
    (hZd:∀ i,Q.map (Z i)=(D i).exponentialRef)
    (L:List ι) (hL:L.Nodup) (hn:2≤L.length)
    {C:ℝ} (hC:0≤C) (hdom:P.map (L.map X).sum≤ENNReal.ofReal C • volume) :
    Q.map (L.map Z).sum≤ENNReal.ofReal C • volume := by
  rw [map_list_sum_independent Z hZ hmZ L hL]
  have HZ : convolutionList (L.map fun i↦Q.map (Z i))=generalExpLaw (L.map D) := by
    unfold generalExpLaw
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hZd i
  rw [HZ]
  apply sharp _ (by simpa using hn) hC
  rw [map_list_sum_independent X hX hmX L hL] at hdom
  have HX : convolutionList (L.map fun i↦P.map (X i))=generalSumLaw (L.map D) := by
    unfold generalSumLaw
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hXd i
  rwa [HX] at hdom

#print axioms map_list_sum_independent
#print axioms independent_sum_of_convolution
end ReverseRogozin
