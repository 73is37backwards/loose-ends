module
public import problems.avkhadiev_hardy_problem8.lean.HardyCutoff

@[expose] public section

namespace AvkhadievHardyProblem8

open Filter Topology
namespace HardyTestBridge

/-- An inequality on every test passes to the limits of an admissible sequence
of tests with convergent mass and energy. The type T is the class of admissible
tests, not the class of cutoff functions. -/
theorem limit_test_inequality {T : Type*}
    (lam M E : ℝ) (mass energy : T → ℝ) (v : ℕ → T)
    (hineq : ∀ u, lam * mass u ≤ energy u)
    (hM : Tendsto (fun j => mass (v j)) atTop (𝓝 M))
    (hE : Tendsto (fun j => energy (v j)) atTop (𝓝 E)) :
    lam * M ≤ E := by
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := lam)).mul hM)
    hE (fun j => hineq (v j))

/-- Taking p-th roots of the limiting test inequality. -/
theorem root_test_inequality (p lam M E : ℝ)
    (hp : 0 < p) (hlam : 0 ≤ lam) (hM : 0 ≤ M) (hineq : lam * M ≤ E) :
    lam ^ (1 / p) * M ^ (1 / p) ≤ E ^ (1 / p) := by
  rw [← Real.mul_rpow hlam hM]
  exact Real.rpow_le_rpow (mul_nonneg hlam hM) hineq (div_nonneg zero_le_one hp.le)

/-- Convert a bound on the p-th root back to the original constant. -/
theorem unroot_bound (p lam K : ℝ) (hp : 0 < p) (hlam : 0 ≤ lam)
    (hbound : lam ^ (1 / p) ≤ K) : lam ≤ K ^ p := by
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hlam _) hbound hp.le
  rw [← Real.rpow_mul hlam] at hh
  have he : 1 / p * p = 1 := by field_simp [hp.ne']
  rwa [he, Real.rpow_one] at hh

/-- Quantitative closure theorem for the abstract weighted-test scheme.

For each sufficiently large cutoff parameter L, v L is a sequence **of
admissible tests**, with mass and energy limits M L and E L. These are explicit
hypotheses; this theorem does not prove interior smooth approximation or its
weighted convergence. The remaining analytic assumptions are the mass lower
bound, the annular linear upper bound and the cutoff Minkowski estimate. At
p=1 the monotone core controls the mass dichotomy; it is not required for p>1.

No upper bound on the original Hardy quotient is assumed. The only assumption
on the candidate constant lam is that its inequality holds for all admissible
tests. -/
theorem cutoff_test_upper_bound {T : Type*}
    (p lam K c B : ℝ) (mass energy : T → ℝ)
    (v : ℝ → ℕ → T) (M E outer core radiusMap : ℝ → ℝ)
    (hp : 1 ≤ p) (hK : 0 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hineq : ∀ u, lam * mass u ≤ energy u)
    (hseq : ∀ᶠ L in atTop,
      Tendsto (fun j => mass (v L j)) atTop (𝓝 (M L)) ∧
      Tendsto (fun j => energy (v L j)) atTop (𝓝 (E L)))
    (hM : ∀ᶠ L in atTop, c ≤ M L)
    (hOuter0 : ∀ᶠ L in atTop, 0 ≤ outer L)
    (hOuter : ∀ᶠ L in atTop, outer L ≤ B * L)
    (hMinkowski : ∀ᶠ L in atTop,
      E L ^ (1 / p) ≤ K * M L ^ (1 / p) + (1 / L) * outer L ^ (1 / p))
    (hEndpoint : p = 1 → Monotone core ∧
      (∀ᶠ L in atTop, core L ≤ M L) ∧
      (∀ᶠ L in atTop, outer L ≤ core (radiusMap L))) :
    lam ≤ K ^ p := by
  by_cases hlam : 0 ≤ lam
  · have hp0 : 0 < p := by linarith
    have hlower : ∀ᶠ L in atTop, lam * M L ≤ E L := by
      filter_upwards [hseq] with L hL
      exact limit_test_inequality lam (M L) (E L) mass energy (v L)
        hineq hL.1 hL.2
    rcases eq_or_lt_of_le hp with hp1 | hpgt
    · have hEndpoint' := hEndpoint hp1.symm
      have hcase := HardyCutoff.mass_dichotomy core M outer radiusMap
        hEndpoint'.1 hEndpoint'.2.1 hEndpoint'.2.2
      have hUpper : ∀ᶠ L in atTop, E L ≤ K * M L + (1 / L) * outer L := by
        simpa [← hp1, Real.rpow_one] using hMinkowski
      have h := HardyCutoff.endpoint_cutoff_bound
        1 B lam K c M E (fun L => (1 / L) * outer L) outer
        zero_le_one hc hM hlower hUpper (Filter.Eventually.of_forall fun _ => le_rfl)
        hOuter hcase
      simpa [← hp1] using h
    · have hrootLower : ∀ᶠ L in atTop, lam ^ (1 / p) * M L ^ (1 / p) ≤
          E L ^ (1 / p) := by
        filter_upwards [hM, hlower] with L hML hL
        exact root_test_inequality p lam (M L) (E L) hp0 hlam (hc.le.trans hML) hL
      have hrootM : ∀ᶠ L in atTop, c ^ (1 / p) ≤ M L ^ (1 / p) := by
        filter_upwards [hM] with L hL
        exact (HardyCutoff.positive_root_mass_lower p c (M L) hp0 hc hL).2
      have hrootc : 0 < c ^ (1 / p) := Real.rpow_pos_of_pos hc _
      have herr : ∀ᶠ L in atTop, (1 / L) * outer L ^ (1 / p) ≤
          (1 * B ^ (1 / p)) * L ^ (1 / p - 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hOuter0, hOuter] with L hL hO0 hO
        exact HardyCutoff.annular_power_error p 1 B L (outer L)
          hp0 zero_le_one hB hL hO0 hO
      have h := HardyCutoff.p_cutoff_bound p (1 * B ^ (1 / p))
        (lam ^ (1 / p)) K (c ^ (1 / p))
        (fun L => M L ^ (1 / p)) (fun L => E L ^ (1 / p))
        (fun L => (1 / L) * outer L ^ (1 / p))
        hpgt hrootc hrootM hrootLower hMinkowski herr
      exact unroot_bound p lam K hp0 hlam h
  · exact (le_of_not_ge hlam).trans (Real.rpow_nonneg hK _)

/-- Exact dimension-dependent statement, conditional only on the displayed
test-family analytical estimates (the geometry that yields them is separate). -/
theorem weighted_hardy_upper_bound {T : Type*}
    (n : ℕ) (p lam c B : ℝ) (mass energy : T → ℝ)
    (v : ℝ → ℕ → T) (M E outer core radiusMap : ℝ → ℝ)
    (hn : 4 ≤ n) (hp : 1 ≤ p) (hc : 0 < c) (hB : 0 ≤ B)
    (hineq : ∀ u, lam * mass u ≤ energy u)
    (hseq : ∀ᶠ L in atTop,
      Tendsto (fun j => mass (v L j)) atTop (𝓝 (M L)) ∧
      Tendsto (fun j => energy (v L j)) atTop (𝓝 (E L)))
    (hM : ∀ᶠ L in atTop, c ≤ M L)
    (hOuter0 : ∀ᶠ L in atTop, 0 ≤ outer L)
    (hOuter : ∀ᶠ L in atTop, outer L ≤ B * L)
    (hMinkowski : ∀ᶠ L in atTop,
      E L ^ (1 / p) ≤ ((n : ℝ) - 2) / p * M L ^ (1 / p) +
        (1 / L) * outer L ^ (1 / p))
    (hEndpoint : p = 1 → Monotone core ∧
      (∀ᶠ L in atTop, core L ≤ M L) ∧
      (∀ᶠ L in atTop, outer L ≤ core (radiusMap L))) :
    lam ≤ (((n : ℝ) - 2) / p) ^ p := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 0 ≤ ((n : ℝ) - 2) / p := div_nonneg (by linarith) (by linarith)
  exact cutoff_test_upper_bound p lam (((n : ℝ) - 2) / p) c B mass energy
    v M E outer core radiusMap hp hK hc hB hineq hseq hM hOuter0 hOuter
    hMinkowski hEndpoint

/-- The infimum of the test quotients is a universal lower test constant,
provided the tests have strictly positive masses and nonnegative energies.
This relates the universal-inequality formulation to the source quotient. -/
theorem quotient_infimum_inequality {T : Type*} (mass energy : T → ℝ)
    (hm : ∀ u, 0 < mass u) (he : ∀ u, 0 ≤ energy u) :
    ∀ u, sInf (Set.range fun t => energy t / mass t) * mass u ≤ energy u := by
  intro u
  have hb : BddBelow (Set.range fun t => energy t / mass t) := by
    refine ⟨0, ?_⟩
    rintro z ⟨t, rfl⟩
    exact div_nonneg (he t) (hm t).le
  exact (le_div_iff₀ (hm u)).mp (csInf_le hb ⟨u, rfl⟩)

/-- The source-style infimum of weighted quotients satisfies the target upper
bound once the concrete admissible test family and displayed estimates are
established. No universal Hardy inequality is assumed in this formulation. -/
theorem weighted_hardy_quotient_upper_bound {T : Type*}
    (n : ℕ) (p c B : ℝ) (mass energy : T → ℝ)
    (v : ℝ → ℕ → T) (M E outer core radiusMap : ℝ → ℝ)
    (hn : 4 ≤ n) (hp : 1 ≤ p) (hc : 0 < c) (hB : 0 ≤ B)
    (hm : ∀ u, 0 < mass u) (he : ∀ u, 0 ≤ energy u)
    (hseq : ∀ᶠ L in atTop,
      Tendsto (fun j => mass (v L j)) atTop (𝓝 (M L)) ∧
      Tendsto (fun j => energy (v L j)) atTop (𝓝 (E L)))
    (hM : ∀ᶠ L in atTop, c ≤ M L)
    (hOuter0 : ∀ᶠ L in atTop, 0 ≤ outer L)
    (hOuter : ∀ᶠ L in atTop, outer L ≤ B * L)
    (hMinkowski : ∀ᶠ L in atTop,
      E L ^ (1 / p) ≤ ((n : ℝ) - 2) / p * M L ^ (1 / p) +
        (1 / L) * outer L ^ (1 / p))
    (hEndpoint : p = 1 → Monotone core ∧
      (∀ᶠ L in atTop, core L ≤ M L) ∧
      (∀ᶠ L in atTop, outer L ≤ core (radiusMap L))) :
    sInf (Set.range fun t => energy t / mass t) ≤ (((n : ℝ) - 2) / p) ^ p := by
  exact weighted_hardy_upper_bound n p _ c B mass energy v M E outer core radiusMap
    hn hp hc hB (quotient_infimum_inequality mass energy hm he)
    hseq hM hOuter0 hOuter hMinkowski hEndpoint

end HardyTestBridge

#print axioms HardyTestBridge.limit_test_inequality
#print axioms HardyTestBridge.root_test_inequality
#print axioms HardyTestBridge.unroot_bound
#print axioms HardyTestBridge.cutoff_test_upper_bound
#print axioms HardyTestBridge.weighted_hardy_upper_bound
#print axioms HardyTestBridge.quotient_infimum_inequality

#print axioms HardyTestBridge.weighted_hardy_quotient_upper_bound

end AvkhadievHardyProblem8
