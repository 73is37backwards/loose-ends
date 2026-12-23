module

public import problems.maximal_kernel_instability.lean.ScaleSplit
public import problems.maximal_kernel_instability.lean.AverageLimits
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

set_option warningAsError true

open Filter MeasureTheory Topology
namespace KernelInstability

theorem integrable_average_integrand (K f : ℝ → ℝ) (x r M : ℝ)
    (hK : Integrable K) (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) :
    Integrable (fun y : ℝ => K y * f (x-r*y)) := by
  have hh : Continuous (fun y : ℝ => x-r*y) := by fun_prop
  refine (hK.norm.const_mul M).mono' (hK.aestronglyMeasurable.mul
    (hf.comp hh.measurable).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)

theorem avg_nonneg (K f : ℝ → ℝ) (x r : ℝ)
    (hK0 : ∀ y, 0 ≤ K y) (hf0 : ∀ y, 0 ≤ f y) :
    0 ≤ Avg K f x r := by
  exact integral_nonneg (fun y => mul_nonneg (hK0 y) (hf0 _))

theorem avg_le (K f : ℝ → ℝ) (x r M : ℝ)
    (hK : Integrable K) (hmass : ∫ y, K y = 1) (hK0 : ∀ y, 0 ≤ K y)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y) :
    Avg K f x r ≤ M := by
  have h := integral_mono (integrable_average_integrand K f x r M hK hf hbound)
    (hK.mul_const M) (fun y => mul_le_mul_of_nonneg_left
    (show f (x-r*y) ≤ M by simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hbound (x-r*y))
    (hK0 y))
  simpa only [Avg, integral_mul_const, hmass, one_mul] using h

noncomputable def Dilate (K : ℝ → ℝ) (S : ℝ) (y : ℝ) := S⁻¹ * K (y/S)

noncomputable def MixKernel (ψ K : ℝ → ℝ) (η S : ℝ) (y : ℝ) :=
  (1-η)*ψ y + η*Dilate K S y

theorem integrable_dilate (K : ℝ → ℝ) (S : ℝ) (hK : Integrable K) (hS : 0 < S) :
    Integrable (Dilate K S) :=
  (hK.comp_div hS.ne').const_mul _

theorem avg_dilate (K f : ℝ → ℝ) (x S r : ℝ) (hS : 0 < S) :
    Avg (Dilate K S) f x r = Avg K f x (S*r) := by
  let g : ℝ → ℝ := fun y => K y * f (x-(S*r)*y)
  calc
    Avg (Dilate K S) f x r = ∫ y : ℝ, S⁻¹ * g (y/S) := by
      unfold Avg
      apply integral_congr_ae
      filter_upwards with y
      have hh : x-r*y = x-(S*r)*(y/S) := by field_simp
      rw [hh]
      dsimp [Dilate, g]
      ring
    _ = S⁻¹ * (∫ y : ℝ, g (y/S)) := integral_const_mul _ _
    _ = Avg K f x (S*r) := by
      rw [Measure.integral_comp_div, abs_of_pos hS, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]
      rfl

theorem avg_mix (ψ K f : ℝ → ℝ) (x η S r M : ℝ)
    (hψ : Integrable ψ) (hK : Integrable K) (hS : 0 < S)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) :
    Avg (MixKernel ψ K η S) f x r =
      Mix (Avg ψ f x) (Avg K f x) η S r := by
  unfold Avg MixKernel Mix
  have hi := integrable_average_integrand ψ f x r M hψ hf hbound
  have hj := integrable_average_integrand (Dilate K S) f x r M (integrable_dilate K S hK hS) hf hbound
  calc
    (∫ y, ((1-η)*ψ y+η*Dilate K S y)*f (x-r*y)) =
      ∫ y, (1-η)*(ψ y*f (x-r*y))+η*(Dilate K S y*f (x-r*y)) := by
        apply integral_congr_ae
        filter_upwards with y
        ring
    _ = (1-η)*(∫ y,ψ y*f (x-r*y))+η*(∫ y,Dilate K S y*f (x-r*y)) := by
        rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul]
    _ = _ := by
      change (1-η)*Avg ψ f x r + η*Avg (Dilate K S) f x r =
        (1-η)*Avg ψ f x r + η*Avg K f x (S*r)
      rw [avg_dilate K f x S r hS]

noncomputable def Maximal (K f : ℝ → ℝ) (x : ℝ) : ℝ := PosSup (Avg K f x)

theorem kernel_normalized_maximal_split
    (ψ K f : ℝ → ℝ) (x M T η : ℝ)
    (hψη : Integrable ψ) (hK : Integrable K)
    (hψmass : ∫ y, ψ y = 1) (hKmass : ∫ y, K y = 1)
    (hψ0 : ∀ y, 0 ≤ ψ y) (hK0 : ∀ y, 0 ≤ K y)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hcompact : ∀ y, T < |y| → f y = 0) (hc : ContinuousAt f x)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ S0 > 0, ∀ S, S0 < S →
      |Maximal (MixKernel ψ K η S) f x -
        max ((1-η)*Maximal ψ f x) ((1-η)*f x+η*Maximal K f x)| ≤ ε := by
  have hs := avg_small ψ f x M hψη hψmass hf hbound hc
  have hl := avg_large K f x M T hK hf hbound hcompact
  have hs' : ∀ δ > 0, ∃ t > 0, ∀ r > 0, r<t → |Avg ψ f x r-f x|≤δ := by
    intro δ hδ
    have hh := Metric.tendsto_nhds.mp hs δ hδ
    obtain ⟨t, ht, h⟩ := Metric.eventually_nhds_iff.mp hh
    refine ⟨t,ht,?_⟩
    intro r hr hrt
    have hd : dist r 0 < t := by simpa [Real.dist_eq, abs_of_pos hr] using hrt
    have hh' := h hd
    exact le_of_lt (by simpa [Real.dist_eq] using hh')
  have hl' : ∀ δ > 0, ∃ t > 0, ∀ r, t<r → Avg K f x r≤δ := by
    intro δ hδ
    obtain ⟨t, ht⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hl δ hδ)
    refine ⟨max 1 t, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    intro r hr
    have h := ht r (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr))
    have hh : |Avg K f x r| < δ := by simpa [Real.dist_eq] using h
    exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hh)
  obtain ⟨S0,hS0,h⟩ := two_scale_sup_convergence (Avg ψ f x) (Avg K f x) (f x) M M η hη0 hη1
    (fun r _ => avg_le ψ f x r M hψη hψmass hψ0 hf hbound hf0)
    (fun r _ => avg_le K f x r M hK hKmass hK0 hf hbound hf0)
    (fun r _ => avg_nonneg K f x r hK0 hf0) hs' hl' ε hε
  refine ⟨S0,hS0,?_⟩
  intro S hS
  have hSpos := lt_trans hS0 hS
  have heq : Avg (MixKernel ψ K η S) f x = Mix (Avg ψ f x) (Avg K f x) η S := by
    funext r
    exact avg_mix ψ K f x η S r M hψη hK hSpos hf hbound
  unfold Maximal
  rw [heq]
  exact h S hS


end KernelInstability
