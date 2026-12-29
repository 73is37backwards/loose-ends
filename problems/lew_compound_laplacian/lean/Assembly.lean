module
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace LewSharpOrder
open scoped BigOperators

/-- Substitute the threshold chosen for the oriented pair estimate. The
    proof only uses algebra, with c³ = k and c positive. -/
theorem optimize_pathwise (k c D E : ℝ)
    (hc : 0 < c) (hcube : c ^ 3 = k)
    (hpath : E ≤ (k+D)/(1/(4*c)) + 8*k^2*(1/(4*c))^2) :
    E ≤ (9/2)*k*c + 4*c*D := by
  calc
    E ≤ (k+D)/(1/(4*c)) + 8*k^2*(1/(4*c))^2 := hpath
    _ = (9/2)*k*c + 4*c*D := by
      rw [← hcube]
      field_simp [ne_of_gt hc]; ring

/-- The oriented-edge estimate is obtained with no division by a
    possibly zero hole marginal. Only the positive global threshold is divided. -/
theorem optimize_scaled (k c D E : ℝ)
    (hc : 0 < c) (hcube : c ^ 3 = k)
    (hpath : (1/(4*c))*E ≤ k+D+8*(1/(4*c))^3*k^2) :
    E ≤ (9/2)*k*c + 4*c*D := by
  have ht : 0 < 1/(4*c) := by positivity
  apply optimize_pathwise k c D E hc hcube
  calc
    E ≤ (k+D+8*(1/(4*c))^3*k^2)/(1/(4*c)) :=
      (le_div_iff₀ ht).mpr (by simpa [mul_comm] using hpath)
    _ = (k+D)/(1/(4*c)) + 8*k^2*(1/(4*c))^2 := by
      field_simp [ne_of_gt hc]

/-- A finite weighted average of the optimized conditional bound. The
    variance budget is explicit, rather than a probability-space axiom. -/
theorem average_upper {ι : Type*} (s : Finset ι) (w D E : ι → ℝ)
    (k c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hnorm : ∑ i ∈ s, w i = 1)
    (hD : ∑ i ∈ s, w i * D i ≤ 2*k)
    (hpath : ∀ i ∈ s, E i ≤ (9/2)*k*c + 4*c*D i) :
    ∑ i ∈ s, w i * E i ≤ (25/2)*k*c := by
  calc
    ∑ i ∈ s, w i * E i ≤ ∑ i ∈ s, w i * ((9/2)*k*c+4*c*D i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpath i hi) (hw i hi)
    _ = ((9/2)*k*c)*(∑ i ∈ s, w i) + 4*c*(∑ i ∈ s, w i*D i) := by
      simp only [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have h : ∑ i ∈ s, w i*(4*c*D i) = 4*c*(∑ i ∈ s,w i*D i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h]
      ring
    _ ≤ (25/2)*k*c := by
      rw [hnorm]
      have h := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 4*c)
      linarith

/-- Retention ≥1/2 yields the universal power bound once finite pinning
    and the fermionic bridge supply their explicit hypotheses. -/
theorem retention_upper (k c A initial retention : ℝ)
    (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hr : 1/2 ≤ retention) (he : A = retention*initial)
    (ha : A ≤ (25/2)*k*c) : initial ≤ 25*k*c := by
  by_cases hn : initial ≤ 0
  · exact hn.trans (by positivity)
  · have h := mul_le_mul_of_nonneg_right hr (le_of_lt (lt_of_not_ge hn))
    rw [he] at ha
    linarith

/-- The full algebraic assembly: a finite pinned family with a preserved
    energy average and the stated variance budget suffices for the bound.
    The hypotheses are proved in the separate graph and pinning layers. -/
theorem upper_from_finite_pinning {ι : Type*} (s : Finset ι) (w D E : ι → ℝ)
    (k c initial retention : ℝ)
    (hk : 0 ≤ k) (hc : 0 < c) (hcube : c ^ 3 = k)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hnorm : ∑ i ∈ s, w i = 1)
    (hD : ∑ i ∈ s, w i*D i ≤ 2*k)
    (hpath : ∀ i ∈ s, (1/(4*c))*E i ≤ k+D i+8*(1/(4*c))^3*k^2)
    (hr : 1/2 ≤ retention)
    (he : ∑ i ∈ s, w i*E i = retention*initial) : initial ≤ 25*k*c := by
  apply retention_upper k c (∑ i ∈ s, w i*E i) initial retention hk hc.le hr he
  apply average_upper s w D E k c hc.le hw hnorm hD
  intro i hi
  exact optimize_scaled k c (D i) (E i) hc hcube (hpath i hi)

/-- The positive cube root exists with the threshold constraint. -/
theorem cubeRoot (k : ℝ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 ≤ c ∧ c ^ 3 = k ∧ k*c = k ^ (4/3 : ℝ) := by
  have hk0 : 0 ≤ k := by linarith
  have hkpos : 0 < k := by linarith
  refine ⟨k^(1/3 : ℝ), Real.one_le_rpow hk (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hk0]
    norm_num
  · conv_lhs => lhs; rw [← Real.rpow_one k]
    rw [← Real.rpow_add hkpos]
    congr 1
    norm_num

/-- Turn a cube-root-parameterized estimate into the usual real power. -/
theorem power_bound_of_cube (k E : ℝ) (hk : 1 ≤ k)
    (h : ∀ c : ℝ, 1 ≤ c → c^3=k → E≤25*k*c) :
    E ≤ 25*k^(4/3 : ℝ) := by
  obtain ⟨c,hc,hcube,hprod⟩ := cubeRoot k hk
  calc E ≤ 25*k*c := h c hc hcube
       _ = 25*k^(4/3 : ℝ) := by rw [← hprod]; ring

end LewSharpOrder
#print axioms LewSharpOrder.optimize_pathwise
#print axioms LewSharpOrder.average_upper
#print axioms LewSharpOrder.retention_upper

#print axioms LewSharpOrder.optimize_scaled
#print axioms LewSharpOrder.upper_from_finite_pinning

#print axioms LewSharpOrder.cubeRoot
#print axioms LewSharpOrder.power_bound_of_cube
