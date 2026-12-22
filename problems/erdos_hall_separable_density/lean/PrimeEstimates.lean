module

public import problems.erdos_hall_separable_density.lean.Mertens
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section
namespace ErdosHall
open Finset Filter
open scoped Topology BigOperators
noncomputable section

/-- The first Mertens estimate in its bounded-error formulation. -/
def MertensWeighted : Prop :=
  ∃ B:ℝ,0≤B ∧ ∀ Y:ℕ,2≤Y →
    |(∑ p∈primesUpTo Y,Real.log (p:ℝ)/(p:ℝ))-Real.log (Y:ℝ)|≤B

/-- The logarithmic expectation bound for truncated prime valuations,
deduced from the first Mertens estimate. -/
theorem weighted_log_bound (h : MertensWeighted) :
    ∃ D:ℝ,0<D ∧ ∀ Y:ℕ,2≤Y →
      (∑ p∈primesUpTo Y,Real.log (p:ℝ)/((p:ℝ)-1))≤D*Real.log (Y:ℝ) := by
  obtain ⟨B,hB,h⟩ := h
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*(1+B/Real.log 2),by positivity,?_⟩
  intro Y hY
  have hY' : (2:ℝ)≤Y := by exact_mod_cast hY
  have hlog : Real.log 2≤Real.log (Y:ℝ) := Real.log_le_log (by norm_num) hY'
  have H := (abs_le.mp (h Y hY)).2
  have H1 : (∑ p∈primesUpTo Y,Real.log (p:ℝ)/(p:ℝ)) ≤ Real.log (Y:ℝ)+B := by linarith
  have H2 : (∑ p∈primesUpTo Y,Real.log (p:ℝ)/((p:ℝ)-1)) ≤
      2*(∑ p∈primesUpTo Y,Real.log (p:ℝ)/(p:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hprime := (mem_filter.mp hp).2
    have hp2 : (2:ℝ)≤p := by exact_mod_cast hprime.two_le
    have hp0 : 0<(p:ℝ) := by linarith
    have hp1 : 0<(p:ℝ)-1 := by linarith
    have hlogp : 0≤Real.log (p:ℝ) := Real.log_nonneg (by linarith)
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hp1 hp0).2
    nlinarith
  have H3 : B≤(B/Real.log 2)*Real.log (Y:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hlog (div_nonneg hB hlog2.le)
    rw [div_mul_cancel₀ _ hlog2.ne'] at H
    exact H
  nlinarith

theorem primeSum_tendsto_atTop (h : MertensRecip) : Tendsto primeSum atTop atTop := by
  obtain ⟨B,hB⟩ := h
  have hl : Tendsto (fun Y:ℕ=>Real.log (Real.log (Y:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have H := hB.add_atTop hl
  apply H.congr'
  exact Filter.Eventually.of_forall (fun Y=>by dsimp; ring)

/-- Mean number of small primes with exponent exactly one. -/
def oneMean (Y : ℕ) : ℝ :=
  ∑ p∈primesUpTo Y,(1-1/(p:ℝ))/(p:ℝ)

theorem oneMean_ge_half (Y : ℕ) : primeSum Y/2≤oneMean Y := by
  unfold primeSum oneMean
  rw [sum_div]
  apply sum_le_sum
  intro p hp
  have hp2 : (2:ℝ)≤p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have hp0 : 0<(p:ℝ) := by linarith
  have H : 1/(p:ℝ)≤1/2 := (div_le_div_iff₀ hp0 (by norm_num)).2 (by linarith)
  rw [inv_eq_one_div,div_div]
  apply (div_le_div_iff₀ (by positivity) hp0).2
  nlinarith

theorem oneMean_large (h : MertensRecip) (ε : ℝ) (hε:0<ε) :
    ∃ Y0:ℕ,∀ Y≥Y0,4≤oneMean Y ∧ 4≤ε*oneMean Y := by
  have H := tendsto_atTop.1 (primeSum_tendsto_atTop h) (max 8 (8/ε))
  obtain ⟨Y0,hY0⟩ := eventually_atTop.1 H
  refine ⟨Y0,?_⟩
  intro Y hY
  have HH := hY0 Y hY
  have H1 : 8≤primeSum Y := (le_max_left _ _).trans HH
  have H2 : 8/ε≤primeSum Y := (le_max_right _ _).trans HH
  have H3 := oneMean_ge_half Y
  have H4 := (div_le_iff₀ hε).1 H2
  have H5 := mul_le_mul_of_nonneg_left H3 hε.le
  constructor <;> nlinarith

theorem rough_primeProd_small (h : MertensProd) (ε:ℝ) (hε:0<ε) :
    ∃ P:ℕ,2≤P ∧ primeProd P<ε := by
  obtain ⟨K,hK,hlim⟩ := h
  have h1 := hlim.eventually (gt_mem_nhds (show K<K+1 by linarith))
  have hl : Tendsto (fun Y:ℕ=>Real.log (Y:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := tendsto_atTop.1 hl ((K+2)/ε)
  obtain ⟨P,hP,hP1,hP2⟩ := ((eventually_ge_atTop (2:ℕ)).and (h1.and h2)).exists
  have hL : 0<Real.log (P:ℝ) := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  change primeProd P*Real.log (P:ℝ)<K+1 at hP1
  change (K+2)/ε≤Real.log (P:ℝ) at hP2
  have H := (div_le_iff₀ hε).1 hP2
  refine ⟨P,hP,?_⟩
  by_contra! h
  have H' := mul_le_mul_of_nonneg_right h hL.le
  nlinarith

#print axioms weighted_log_bound
#print axioms oneMean_large
#print axioms rough_primeProd_small
end
end ErdosHall

