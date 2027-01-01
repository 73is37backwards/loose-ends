module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter Finset MeasureTheory intervalIntegral
open scoped Topology Interval

def leftRiemann (f : ℝ → ℝ) (n : ℕ) : ℝ := (∑ j∈range n,f (j/(n:ℝ)))/(n:ℝ)

/-- Riemann convergence for uniform left-endpoint partitions, proved with
uniform continuity on the compact interval. -/
theorem leftRiemann_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (leftRiemann f) atTop (𝓝 (∫ x in (0:ℝ)..1,f x)) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn : ContinuousOn f (Set.Icc (0:ℝ) 1))
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.1 huc (ε/2) (by linarith)
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_order.1 hinv).2 δ hδ,eventually_gt_atTop (0:ℕ)] with n hnδ hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let a (j : ℕ) : ℝ := (j:ℝ)/(n:ℝ)
  have hd j : a (j+1)-a j=(n:ℝ)⁻¹ := by unfold a; rw [Nat.cast_add,Nat.cast_one,add_div,one_div]; ring
  have a0 : a 0=0 := by simp [a]
  have an : a n=1 := div_self hnR.ne'
  have hsplit : ∑ j∈range n,∫ x in a j..a (j+1),f x = ∫ x in (0:ℝ)..1,f x := by
    rw [sum_integral_adjacent_intervals (fun k hk => hf.intervalIntegrable _ _),a0,an]
  have hcell : ∀ j<n, |f (a j)/(n:ℝ) - ∫ x in a j..a (j+1),f x|≤(n:ℝ)⁻¹*(ε/2) := by
    intro j hj
    have hj0 : 0≤a j := by unfold a; positivity
    have hj1 : a (j+1)≤1 := (div_le_one hnR).2 (by exact_mod_cast (show j+1≤n by omega))
    have hstep : a j≤a (j+1) := by linarith [hd j,inv_pos.mpr hnR]
    have hpoint (x : ℝ) (hx : x∈Set.uIoc (a j) (a (j+1))) : ‖f (a j)-f x‖≤ε/2 := by
      rw [Set.uIoc_of_le hstep] at hx
      have hx0 : 0≤x := hj0.trans hx.1.le
      have hx1 : x≤1 := hx.2.trans hj1
      have hm : dist (a j) x < δ := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
        linarith [hd j,hx.2]
      have hr := hu (a j) ⟨hj0,hstep.trans hj1⟩ x ⟨hx0,hx1⟩ hm
      simpa only [Real.dist_eq,Real.norm_eq_abs] using hr.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε/2) (f:=fun x=>f (a j)-f x) hpoint
    have he : (∫ x in a j..a (j+1),f (a j)-f x)=f (a j)/(n:ℝ)-(∫ x in a j..a (j+1),f x) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),intervalIntegral.integral_const,hd j,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [he,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hstep),hd j] at hnorm
    linarith
  rw [Real.dist_eq,leftRiemann,←hsplit,Finset.sum_div,←Finset.sum_sub_distrib]
  calc
    _≤∑ j∈range n,|f (a j)/(n:ℝ)-(∫ x in a j..a (j+1),f x)| := abs_sum_le_sum_abs _ _
    _≤∑ _j∈range n,(n:ℝ)⁻¹*(ε/2) := sum_le_sum (fun j hj => hcell j (mem_range.mp hj))
    _=ε/2 := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp [hnR.ne']
    _<ε := by linarith

def criticalIntegrand (a t : ℝ) : ℝ := Real.exp (a*t)*(1-t)^2

def criticalIntegral (a : ℝ) : ℝ := ∫ t in (0:ℝ)..1, criticalIntegrand a t

theorem criticalIntegrand_continuous (a : ℝ) : Continuous (criticalIntegrand a) := by unfold criticalIntegrand; fun_prop

theorem criticalIntegral_pos (a : ℝ) : 0<criticalIntegral a := by
  unfold criticalIntegral
  apply intervalIntegral.integral_pos (by norm_num) (criticalIntegrand_continuous a).continuousOn
  · intro x hx; unfold criticalIntegrand; positivity
  · refine ⟨0,by norm_num,?_⟩
    simp [criticalIntegrand]

theorem critical_Riemann_limit (a : ℝ) :
    Tendsto (fun n : ℕ => (∑ j∈range (n+1),criticalIntegrand a (j/(n:ℝ)))/(n:ℝ)) atTop (𝓝 (criticalIntegral a)) := by
  apply (leftRiemann_limit _ (criticalIntegrand_continuous a)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold leftRiemann
  rw [sum_range_succ,div_self (by exact_mod_cast hn.ne' : (n:ℝ)≠0)]
  simp [criticalIntegrand]

end
end Kucheriaviy
