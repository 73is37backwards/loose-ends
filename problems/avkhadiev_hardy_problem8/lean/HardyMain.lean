module
public import problems.avkhadiev_hardy_problem8.lean.HardyMainPrelude
public import problems.avkhadiev_hardy_problem8.lean.HardyActualMinkowski
public import problems.avkhadiev_hardy_problem8.lean.HardyCutoffLimit
public import problems.avkhadiev_hardy_problem8.lean.HardySmoothAdmissibility
public import problems.avkhadiev_hardy_problem8.lean.HardyAdmissibleCutoffs
public import problems.avkhadiev_hardy_problem8.lean.HardyMollifierDCT
public import problems.avkhadiev_hardy_problem8.lean.HardyQuotient

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff NNReal
namespace HardyMain
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem massDensity_integral_eq {n : ℕ} (p : ℝ) (F : Set (E n))
    (hF : IsClosed F) (hne : F.Nonempty) (f : E n → ℝ) :
    (∫ x in Fᶜ, HardyCutoffLimit.massDensity p F f x) =
      HardySmoothAdmissibility.hardyMass volume F p f := by
  unfold HardySmoothAdmissibility.hardyMass HardySmoothAdmissibility.mass
  apply setIntegral_congr_fun hF.measurableSet.compl
  intro x hx
  have hd := (hF.notMem_iff_infDist_pos hne).mp hx
  unfold HardyCutoffLimit.massDensity
  dsimp only
  rw [Real.norm_eq_abs, Real.rpow_neg hd.le]
  norm_num [Real.rpow_ofNat]

theorem energyDensity_integral_eq {n : ℕ} (p : ℝ) (F : Set (E n))
    (hF : IsClosed F) (hne : F.Nonempty) (f : E n → ℝ) :
    (∫ x in Fᶜ, HardyCutoffLimit.energyDensity p F f x) =
      HardySmoothAdmissibility.hardyEnergy volume F p f := by
  unfold HardySmoothAdmissibility.hardyEnergy HardySmoothAdmissibility.energy
  apply setIntegral_congr_fun hF.measurableSet.compl
  intro x hx
  exact HardyCutoffLimit.energyDensity_eq_source p F f x
    ((hF.notMem_iff_infDist_pos hne).mp hx)

/-- Avkhadiev Problem 8, affirmative in every dimension n ≥ 4, every
finite p ≥ 1 and every nonempty proper open subset of Euclidean space.
This is the universal lower-inequality formulation for C_c^∞ tests;
no geometric, density, limit or analytical premise is assumed. -/
theorem weighted_hardy_upper_all_domains_smooth {n : ℕ} (hn : 4 ≤ n) (p lam : ℝ)
    (hp : 1 ≤ p) (F : Set (E n)) (hF : IsClosed F) (hne : F.Nonempty)
    (hΩ : Fᶜ.Nonempty)
    (hSmooth : ∀ u : E n → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ Fᶜ →
      lam * HardySmoothAdmissibility.hardyMass volume F p u ≤
        HardySmoothAdmissibility.hardyEnergy volume F p u) :
    lam ≤ (((n:ℝ)-2)/p)^p := by
  obtain ⟨y,hy⟩ := hne
  have hp0 : 0 < p := by linarith
  apply HardyMainPrelude.bound_from_radial_estimates hn p lam hp F y hF hy hΩ
  · intro L hL
    have hL0 : 0 < L := by linarith
    let eps : ℕ → ℝ := fun i => 1 / ((i:ℝ)+1)
    have heps : ∀ i, 0 < eps i := fun i => by dsimp [eps]; positivity
    have heconv : Tendsto eps atTop (𝓝 0) := by
      have hh : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa [eps, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hh
    let t : ℕ → E n → ℝ := fun i => HardyCutoffLimit.test p L (eps i) F y
    have hin : ∀ i, lam * HardySmoothAdmissibility.hardyMass volume F p (t i) ≤
        HardySmoothAdmissibility.hardyEnergy volume F p (t i) := by
      intro i
      obtain ⟨C,hC⟩ := HardyAdmissibleCutoffs.test_lipschitz n p hL0 (heps i) F y
      obtain ⟨hcomp,hs⟩ := HardyAdmissibleCutoffs.test_admissible_support n p hL0 (heps i) F y
      exact HardySmoothAdmissibility.hardy_smooth_extends_lipschitz volume F hF ⟨y,hy⟩
        p lam hp0 hSmooth (t i) C hC hcomp hs
    have hm := HardyCutoffLimit.boundary_mass_integral_tendsto p L hp0 hL F hF y hy eps heps heconv
    have he := HardyCutoffLimit.boundary_energy_integral_tendsto hn p L hp0 hL F hF y hy eps heps heconv
    simp_rw [massDensity_integral_eq p F hF ⟨y,hy⟩] at hm
    simp_rw [energyDensity_integral_eq p F hF ⟨y,hy⟩] at he
    change Tendsto (fun i => HardySmoothAdmissibility.hardyMass volume F p (t i)) atTop
      (𝓝 (HardySmoothAdmissibility.hardyMass volume F p (HardyMainPrelude.profileCut p F y L))) at hm
    change Tendsto (fun i => HardySmoothAdmissibility.hardyEnergy volume F p (t i)) atTop
      (𝓝 (HardyMainPrelude.energyCut p F y L)) at he
    rw [HardyMainPrelude.mass_matches p hp0 F y hF hy L] at hm
    exact HardyMollifierDCT.hardy_inequality_of_integral_limits lam _ _ _ _ hm he
      (Filter.Eventually.of_forall hin)
  · intro L hL
    exact (HardyActualMinkowski.cutEnergy_minkowski hn p hp F hF y hy L hL).2

/-- Literal C_c^1 universal inequality form from Avkhadiev's statement. -/
theorem weighted_hardy_upper_all_domains {n : ℕ} (hn : 4 ≤ n) (p lam : ℝ)
    (hp : 1 ≤ p) (F : Set (E n)) (hF : IsClosed F) (hne : F.Nonempty)
    (hΩ : Fᶜ.Nonempty)
    (hSmooth : ∀ u : E n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ Fᶜ →
      lam * HardySmoothAdmissibility.hardyMass volume F p u ≤
        HardySmoothAdmissibility.hardyEnergy volume F p u) :
    lam ≤ (((n:ℝ)-2)/p)^p := by
  apply weighted_hardy_upper_all_domains_smooth hn p lam hp F hF hne hΩ
  intro u hu hcomp hs
  exact hSmooth u (hu.of_le (by simp)) hcomp hs

/-- Exact source-style conclusion: the infimum of all nonzero C_c^1
weighted test quotients in arbitrary proper nonempty open Ω=Fᶜ is at most
((n−2)/p)^p for n≥4 and p≥1. -/
theorem avkhadiev_problem8_dimensions_ge_four {n : ℕ} (hn : 4 ≤ n) (p : ℝ)
    (hp : 1 ≤ p) (F : Set (E n)) (hF : IsClosed F) (hne : F.Nonempty)
    (hΩ : Fᶜ.Nonempty) :
    HardyQuotient.hardyConstant volume 1 F p ≤ (((n:ℝ)-2)/p)^p := by
  apply weighted_hardy_upper_all_domains hn p _ hp F hF hne hΩ
  intro u hu hcomp hs
  exact HardyQuotient.hardyConstant_test_lower volume 1 F hF hne p (by linarith) u hu hcomp hs

#print axioms avkhadiev_problem8_dimensions_ge_four
#print axioms massDensity_integral_eq
#print axioms energyDensity_integral_eq
#print axioms weighted_hardy_upper_all_domains_smooth
#print axioms weighted_hardy_upper_all_domains
end
end HardyMain

end AvkhadievHardyProblem8
