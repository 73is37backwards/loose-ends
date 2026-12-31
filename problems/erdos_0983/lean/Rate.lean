module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section

namespace Erdos983Intermediate.Param

/-- Poisson large-deviation rate on the upper side. -/
noncomputable def rate (c : ℝ) : ℝ := c * Real.log c - c + 1

@[simp] theorem rate_one : rate 1 = 0 := by simp [rate]

@[simp] theorem rate_exp_one : rate (Real.exp 1) = 1 := by
  simp [rate]

theorem rate_continuous : Continuous rate :=
  (Real.continuous_mul_log.sub continuous_id).add continuous_const

theorem rate_hasDerivAt {c : ℝ} (hc : c ≠ 0) : HasDerivAt rate (Real.log c) c := by
  have H := ((Real.hasDerivAt_mul_log hc).sub (hasDerivAt_id c)).add_const (1:ℝ)
  convert H using 1
  · funext x
    simp [rate]
  · ring

theorem rate_strictMono : StrictMonoOn rate (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1) rate_continuous.continuousOn
  intro c hc
  rw [interior_Ici] at hc
  have h : 1 < c := hc
  rw [(rate_hasDerivAt (by linarith : c ≠ 0)).deriv]
  exact Real.log_pos h

theorem rate_nonnegative {c : ℝ} (hc : 1 ≤ c) : 0 ≤ rate c := by
  simpa only [rate_one] using rate_strictMono.monotoneOn (show (1:ℝ) ∈ Set.Ici 1 by simp)
    (show c ∈ Set.Ici 1 from hc) hc

theorem rate_large {c : ℝ} (hc : Real.exp 2 ≤ c) : c ≤ rate c := by
  have hpos : 0 < c := (Real.exp_pos 2).trans_le hc
  have hlog : 2 ≤ Real.log c := (Real.le_log_iff_exp_le hpos).mpr hc
  unfold rate
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hlog)]

/-- Every nonnegative rate has exactly one solution on the increasing branch. -/
theorem rate_exists_unique {a : ℝ} (ha : 0 ≤ a) : ∃! c : ℝ, 1 ≤ c ∧ rate c = a := by
  let b := max (Real.exp 2) (max 1 a)
  have h1b : 1 ≤ b := (le_max_left 1 a).trans (le_max_right _ _)
  have hab : a ≤ b := (le_max_right 1 a).trans (le_max_right _ _)
  have hbig : Real.exp 2 ≤ b := le_max_left _ _
  have har : a ≤ rate b := hab.trans (rate_large hbig)
  have haI : a ∈ Set.Icc (rate 1) (rate b) := ⟨by simpa only [rate_one],har⟩
  have hm := intermediate_value_Icc h1b rate_continuous.continuousOn haI
  obtain ⟨c,hc,hca⟩ := hm
  refine ⟨c,⟨hc.1,hca⟩,?_⟩
  intro c' hc'
  exact rate_strictMono.injOn hc'.1 hc.1 (hc'.2.trans hca.symm)

/-- Inverse along the unique branch c ≥ 1. Negative inputs are assigned 1. -/
noncomputable def rateInverse (a : ℝ) : ℝ :=
  if ha : 0 ≤ a then Classical.choose (rate_exists_unique ha).exists else 1

theorem rateInverse_spec {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ rateInverse a ∧ rate (rateInverse a) = a := by
  unfold rateInverse
  simpa only [dite_eq_left ha] using Classical.choose_spec (rate_exists_unique ha).exists

theorem rateInverse_rate {c : ℝ} (hc : 1 ≤ c) : rateInverse (rate c) = c := by
  have H := rateInverse_spec (rate_nonnegative hc)
  exact rate_strictMono.injOn H.1 hc H.2

@[simp] theorem rateInverse_zero : rateInverse 0 = 1 := by
  simpa only [rate_one] using rateInverse_rate (show (1:ℝ) ≤ 1 by rfl)

@[simp] theorem rateInverse_one : rateInverse 1 = Real.exp 1 := by
  have h : (1:ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 by norm_num)
  simpa only [rate_exp_one] using rateInverse_rate h

theorem rateInverse_strictMono : StrictMonoOn rateInverse (Set.Ici 0) := by
  intro a ha b hb hab
  have H := rateInverse_spec ha
  have J := rateInverse_spec hb
  by_contra! h
  have K := rate_strictMono.monotoneOn J.1 H.1 h
  rw [H.2,J.2] at K
  linarith

noncomputable def rateIso : Set.Ici (1:ℝ) ≃o Set.Ici (0:ℝ) :=
  StrictMono.orderIsoOfSurjective
    (fun c : Set.Ici (1:ℝ) => (⟨rate c.val,rate_nonnegative c.property⟩ : Set.Ici (0:ℝ)))
    (fun c d h => rate_strictMono c.property d.property h)
    (fun a => by
      obtain ⟨c,hc,h⟩ := rate_exists_unique a.property
      exact ⟨⟨c,hc.1⟩,Subtype.ext hc.2⟩)

theorem rateInverse_continuousOn : ContinuousOn rateInverse (Set.Ici 0) := by
  let : OrderTopology (Set.Ici (1:ℝ)) := orderTopology_of_ordConnected (t := Set.Ici 1)
  let : OrderTopology (Set.Ici (0:ℝ)) := orderTopology_of_ordConnected (t := Set.Ici 0)
  rw [continuousOn_iff_continuous_domRestrict]
  have H : Continuous (fun a : Set.Ici (0:ℝ) => ((rateIso.symm a : Set.Ici (1:ℝ)) : ℝ)) :=
    continuous_subtype_val.comp rateIso.symm.continuous
  apply H.congr
  intro a
  change (rateIso.symm a).val = rateInverse (a:ℝ)
  symm
  have hx : rate ((rateIso.symm a).val) = a.val := by
    change (rateIso (rateIso.symm a)).val = a.val
    rw [rateIso.apply_symm_apply]
  rw [← hx]
  exact rateInverse_rate (rateIso.symm a).property

end Erdos983Intermediate.Param

open Filter
open scoped Topology
namespace Erdos983Intermediate.Param

/-- Uniform variable-shape limit from every convergent shape subsequence. -/
theorem variable_shape_limit (a v : ℕ → ℝ) (C : ℝ)
    (ha : ∀ᶠ n in atTop, a n ∈ Set.Icc 0 C)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ α ∈ Set.Icc 0 C,
      Tendsto (a ∘ φ) atTop (𝓝 α) →
      Tendsto (v ∘ φ) atTop (𝓝 (rateInverse α))) :
    Tendsto (fun n => v n - rateInverse (a n)) atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨U, hU, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ, hφ, hφall⟩ := extraction_of_frequently_atTop (hbad.and_eventually ha)
  obtain ⟨α, hα, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := a ∘ φ) (fun n => (hφall n).2)
  let χ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  have hlim' : Tendsto (a ∘ χ) atTop (𝓝 α) := hlim
  have hv := h χ hχ α hα hlim'
  have haI : Tendsto (a ∘ χ) atTop (𝓝[Set.Ici 0] α) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim', Eventually.of_forall (fun n => (hφall (ψ n)).2.1)⟩
  have hR : Tendsto (fun n => rateInverse (a (χ n))) atTop (𝓝 (rateInverse α)) :=
    (rateInverse_continuousOn α hα.1).tendsto.comp haI
  have hd : Tendsto (fun n => v (χ n) - rateInverse (a (χ n))) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using hv.sub hR
  obtain ⟨n, hn⟩ := (hd.eventually_mem hU).exists
  exact (hφall (ψ n)).1 hn

/-- Direct rate interval bound from a positive excess and a lower growth bound. -/
theorem exponent_interval {N t L C : ℝ}
    (ht : 0 < t) (htN : t ≤ N) (hL : 0 < L)
    (hgrowth : N * Real.exp (-C * L) ≤ t) :
    Real.log (N/t) / L ∈ Set.Icc 0 C := by
  have hN := ht.trans_le htN
  have hdiv : 0 < N/t := div_pos hN ht
  have h1 : 1 ≤ N/t := (le_div_iff₀ ht).mpr (by simpa using htN)
  refine ⟨div_nonneg (Real.log_nonneg h1) hL.le, (div_le_iff₀ hL).mpr ?_⟩
  apply (Real.log_le_iff_le_exp hdiv).mpr
  rw [div_le_iff₀ ht]
  have H := mul_le_mul_of_nonneg_right hgrowth (Real.exp_pos (C*L)).le
  rw [mul_assoc, ← Real.exp_add, show -C * L + C * L = 0 by ring, Real.exp_zero, mul_one] at H
  exact H.trans_eq (mul_comm t _)

end Erdos983Intermediate.Param
