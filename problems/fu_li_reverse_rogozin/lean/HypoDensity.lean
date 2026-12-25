module

public import problems.fu_li_reverse_rogozin.lean.LogAffineSplit
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open Set MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

/-- Smooth primitive starting at zero. -/
def prim (h : ℝ→ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, h t

lemma prim_deriv {h:ℝ→ℝ} (hh:Continuous h) (x:ℝ) :
    HasDerivAt (prim h) (h x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt

lemma prim_smooth {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (prim h) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (prim_deriv hh.continuous x).differentiableAt,?_⟩
  have H : deriv (prim h) = h := by funext x; exact (prim_deriv hh.continuous x).deriv
  rwa [H]

lemma prim_zero (h : ℝ→ℝ) : prim h 0=0 := by simp [prim]

/-- Globally smooth extension of the positive-side hypoexponential density. -/
def hypoCore : List ℝ → ℝ → ℝ
  | [] => fun _ ↦ 0
  | [a] => fun x ↦ (1/a)*Real.exp (-x/a)
  | a::b::L => fun x ↦ (1/a)*Real.exp (-x/a)*
      prim (fun t ↦ Real.exp (t/a)*hypoCore (b::L) t) x

/-- The probability density corresponding to the nonempty list of positive
exponential scales. The value at zero is irrelevant to its law. -/
def hypoDensity (L : List ℝ) (x : ℝ) : ℝ := if 0≤x then hypoCore L x else 0

@[simp] lemma hypoDensity_nonneg_arg (L : List ℝ) {x:ℝ} (hx:0≤x) :
    hypoDensity L x = hypoCore L x := by simp [hypoDensity,hx]

@[simp] lemma hypoDensity_neg_arg (L : List ℝ) {x:ℝ} (hx:x<0) :
    hypoDensity L x = 0 := by simp [hypoDensity,not_le_of_gt hx]

lemma hypoCore_smooth (L : List ℝ) : ContDiff ℝ ∞ (hypoCore L) := by
  induction L with
  | nil => simp [hypoCore,contDiff_const]
  | cons a L ih =>
    cases L with
    | nil => simp only [hypoCore]; fun_prop
    | cons b T =>
      simp only [hypoCore]
      have h : ContDiff ℝ ∞ (fun t:ℝ ↦ Real.exp (t/a)*hypoCore (b::T) t) := by fun_prop
      have H := prim_smooth h
      fun_prop

theorem hypoDensity_measurable (L : List ℝ) : Measurable (hypoDensity L) := by
  have H := (hypoCore_smooth L).continuous.measurable
  unfold hypoDensity
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) H measurable_const

theorem hypoCore_pos (a : ℝ) (L : List ℝ) (ha : 0<a)
    (hL : ∀ b∈L, 0<b) {x:ℝ} (hx:0<x) : 0<hypoCore (a::L) x := by
  induction L generalizing a x with
  | nil => simp only [hypoCore]; positivity
  | cons b T ih =>
    have hb := hL b (by simp)
    have hT : ∀ c ∈ T, 0<c := by intro c hc; exact hL c (by simp [hc])
    have hh := fun t (ht:0<t) ↦ ih b hb hT ht
    have H : 0<prim (fun t ↦ Real.exp (t/a)*hypoCore (b::T) t) x := by
      unfold prim
      apply intervalIntegral.integral_pos hx
      · have hc := (hypoCore_smooth (b::T)).continuous
        fun_prop
      · intro t ht
        exact (mul_pos (Real.exp_pos _) (hh t ht.1)).le
      · exact ⟨x, ⟨hx.le,le_rfl⟩,mul_pos (Real.exp_pos _) (hh x hx)⟩
    simp only [hypoCore]
    exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) H

lemma hypoCore_zero_of_two (a b : ℝ) (L : List ℝ) : hypoCore (a::b::L) 0=0 := by
  simp [hypoCore,prim_zero]

theorem hypoDensity_nonneg (a : ℝ) (L : List ℝ) (ha:0<a) (hL : ∀ b∈L,0<b) (x:ℝ) :
    0≤hypoDensity (a::L) x := by
  by_cases hx : x<0
  · rw [hypoDensity_neg_arg _ hx]
  rw [hypoDensity_nonneg_arg _ (le_of_not_gt hx)]
  rcases eq_or_lt_of_le (le_of_not_gt hx) with he|hx'
  · subst x
    cases L with
    | nil => simp [hypoCore]; positivity
    | cons b T => rw [hypoCore_zero_of_two]
  · exact (hypoCore_pos a L ha hL hx').le

theorem hypoDensity_pos (a : ℝ) (L : List ℝ) (ha:0<a) (hL : ∀ b∈L,0<b)
    {x:ℝ} (hx:0<x) : 0<hypoDensity (a::L) x := by
  rw [hypoDensity_nonneg_arg _ hx.le]
  exact hypoCore_pos a L ha hL hx

/-- Explicit formula using the actual density, rather than its smooth
extension, at every nonnegative argument. -/
theorem hypoDensity_step (a b : ℝ) (L:List ℝ) {x:ℝ} (hx:0≤x) :
    hypoDensity (a::b::L) x=(1/a)*Real.exp (-x/a)*
      (∫ t in (0:ℝ)..x, Real.exp (t/a)*hypoDensity (b::L) t) := by
  rw [hypoDensity_nonneg_arg _ hx]
  simp only [hypoCore,prim]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx] at ht
  change Real.exp (t/a)*hypoCore (b::L) t=Real.exp (t/a)*hypoDensity (b::L) t
  rw [hypoDensity_nonneg_arg _ ht.1]

theorem hypoDensity_singleton (a x:ℝ) :
    hypoDensity [a] x=if 0≤x then (1/a)*Real.exp (-x/a) else 0 := rfl

#print axioms hypoCore_smooth
#print axioms hypoDensity_pos
#print axioms hypoDensity_step

end ReverseRogozin.Heterogeneous
