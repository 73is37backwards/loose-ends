module
public import problems.avkhadiev_hardy_problem8.lean.HardyAdmissibleCutoffs
public import problems.avkhadiev_hardy_problem8.lean.HardyBoundaryCutoffExtended
public import problems.avkhadiev_hardy_problem8.lean.HardyMass
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric Filter Topology
namespace HardyCutoffLimit
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def test {n : ℕ} (p L eps : ℝ) (F : Set (E n)) (y : E n) : E n → ℝ :=
  HardyAdmissibleCutoffs.test n p L eps F y

def radialProfile {n : ℕ} (p L : ℝ) (F : Set (E n)) (y : E n) (x : E n) : ℝ :=
  HardyMass.cutoff y L x * HardyMass.U p F y x

/-- Identify the concrete global test exactly with the product of the
boundary cutoff, radial cutoff and the original profile. -/
theorem test_eq_product {n : ℕ} (p L eps : ℝ) (hL : 0 < L) (he : 0 < eps)
    (F : Set (E n)) (y : E n) (hy : y ∈ F) :
    test p L eps F y = fun x => HardyBoundaryCutoff.cutoff F eps x *
      HardyMass.cutoff y L x * HardyMass.U p F y x := by
  funext x
  unfold test
  rw [HardyAdmissibleCutoffs.test_eq_unclamped n p hL he hy]
  have hη : HardyAdmissibleCutoffs.eta eps (infDist x F) =
      HardyBoundaryCutoff.cutoff F eps x := by
    unfold HardyAdmissibleCutoffs.eta HardyBoundaryCutoff.cutoff HardyBoundaryCutoff.clip
    rw [show infDist x F / eps - 1 = (infDist x F - eps) / eps by
      field_simp [he.ne']]
  rw [hη]
  unfold HardyMass.cutoff HardyMass.U
  simp only [infDist_singleton]
  ring

/-- For sufficiently small eps, equality holds in a whole neighborhood of
any fixed interior point. This does not require differentiability. -/
theorem test_eventuallyEq_nhds {n : ℕ} (p L : ℝ) (hL : 0 < L)
    (F : Set (E n)) (hF : IsClosed F) (y x : E n) (hy : y ∈ F) (hx : x ∉ F)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i)
    (heconv : Tendsto eps atTop (𝓝 0)) :
    ∀ᶠ i in atTop, test p L (eps i) F y =ᶠ[𝓝 x] radialProfile p L F y := by
  have hd : 0 < infDist x F := (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx
  have hsmall : ∀ᶠ i in atTop, eps i < infDist x F / 4 :=
    (tendsto_order.1 heconv).2 _ (by positivity)
  have hneigh : ∀ᶠ z in 𝓝 x, infDist x F / 2 < infDist z F :=
    ((Metric.continuous_infDist_pt F).continuousAt).eventually
      (lt_mem_nhds (half_lt_self hd))
  filter_upwards [hsmall] with i hi
  filter_upwards [hneigh] with z hz
  have he : 2 * eps i ≤ infDist z F := by linarith
  unfold test radialProfile
  rw [HardyAdmissibleCutoffs.test_eq_radial_of_small_eps n p hL (heps i) hy z he]
  simp [HardyMass.cutoff, HardyMass.U, Metric.infDist_singleton]

theorem test_value_tendsto {n : ℕ} (p L : ℝ) (hL : 0 < L)
    (F : Set (E n)) (hF : IsClosed F) (y x : E n) (hy : y ∈ F) (hx : x ∉ F)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i)
    (heconv : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun i => test p L (eps i) F y x) atTop (𝓝 (radialProfile p L F y x)) := by
  apply Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [test_eventuallyEq_nhds p L hL F hF y x hy hx eps heps heconv] with i hi
  exact hi.eq_of_nhds.symm

/-- Eventual local equality gives eventual exact derivative equality, including
at points where Mathlib's global fderiv is zero by nondifferentiability. -/
theorem test_fderiv_tendsto {n : ℕ} (p L : ℝ) (hL : 0 < L)
    (F : Set (E n)) (hF : IsClosed F) (y x : E n) (hy : y ∈ F) (hx : x ∉ F)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i)
    (heconv : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun i => fderiv ℝ (test p L (eps i) F y) x) atTop
      (𝓝 (fderiv ℝ (radialProfile p L F y) x)) := by
  apply Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [test_eventuallyEq_nhds p L hL F hF y x hy hx eps heps heconv] with i hi
  exact (hi.fderiv_eq (𝕜 := ℝ)).symm

/-- The nonzero support remains in the fixed HardyMass annulus. -/
theorem test_tsupport_ann {n : ℕ} (p L eps : ℝ) (hL : 0 < L) (he : 0 < eps)
    (F : Set (E n)) (y : E n) :
    tsupport (test p L eps F y) ⊆ HardyMass.ann y L := by
  intro x hx
  have hh := HardyAdmissibleCutoffs.test_tsupport_subset n p hL he F y hx
  change Real.exp (-2 * L) ≤ dist y x ∧ dist y x ≤ Real.exp (2 * L)
  rw [dist_comm y x, show -2 * L = -(2 * L) by ring]
  exact ⟨hh.1, hh.2.1⟩

/-- Fixed-annulus gradient domination at the level d·|∇test| ≤ C U.
The radial global Lipschitz bound may depend on fixed L; no sharp cutoff
constant is needed for dominated convergence in eps. -/
theorem uniform_gradient_bound {n : ℕ} (hn : 4 ≤ n) (p L : ℝ)
    (hp : 0 < p) (hL : 0 < L) (F : Set (E n)) (hF : IsClosed F)
    (y : E n) (hy : y ∈ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ eps : ℝ, 0 < eps →
      ∀ᵐ x ∂volume, x ∉ F →
        infDist x F * ‖fderiv ℝ (test p L eps F y) x‖ ≤
          C * (HardyMass.ann y L).indicator (HardyMass.U p F y) x := by
  obtain ⟨Kr, hr⟩ := HardyAdmissibleCutoffs.chiRad_lipschitz hL
  let B : ℝ := Real.exp (2 * L) * Kr
  let K : ℝ := ((n : ℝ) - 2) / p
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hp.le
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨K+B+2, by linarith, ?_⟩
  intro eps he
  have hχLip : LipschitzWith (Kr * 1) (HardyMass.cutoff y L) :=
    hr.comp (LipschitzWith.dist_left y)
  have hD : LipschitzWith 1 (fun z : E n => infDist z F) :=
    Metric.lipschitz_infDist_pt F
  have hR : LipschitzWith 1 (fun z : E n => infDist z {y}) :=
    Metric.lipschitz_infDist_pt {y}
  filter_upwards [hχLip.ae_differentiableAt_of_real (μ := (volume : Measure (E n))),
    hD.ae_differentiableAt_of_real (μ := (volume : Measure (E n))),
    hR.ae_differentiableAt_of_real (μ := (volume : Measure (E n))),
    HardyBoundaryCutoff.cutoff_ae_differentiable (volume : Measure (E n)) F eps he,
    HardyProfile.distance_profile_ae (volume : Measure (E n)) n p F y hF hy hn' hp]
    with x hχ hdx hrx hη hprof hx
  have hd0 : 0 < infDist x F := (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx
  by_cases hAnn : x ∈ HardyMass.ann y L
  · rw [indicator_of_mem hAnn]
    have hdr : infDist x F ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    have hr0 : 0 < infDist x {y} := by
      rw [infDist_singleton]; exact hd0.trans_le hdr
    have hUdiff : DifferentiableAt ℝ (HardyMass.U p F y) x :=
      (HardyProfile.profile_derivative n p (fun z => infDist z F)
        (fun z => infDist z {y}) x hdx.hasFDerivAt hrx.hasFDerivAt hd0 hr0).differentiableAt
    have hU0 : 0 ≤ HardyMass.U p F y x := (HardyMass.U_pos p F y x).le
    have hη0 := HardyBoundaryCutoff.cutoff_nonneg F eps x
    have hη1 := HardyBoundaryCutoff.cutoff_le_one F eps x
    have hχ0 := HardyRadialCutoff.chiRad_nonneg L (dist x y)
    have hχ1 := HardyRadialCutoff.chiRad_le_one L (dist x y)
    have hProfBound : infDist x F * ‖fderiv ℝ (HardyMass.U p F y) x‖ ≤
        K * HardyMass.U p F y x := by
      have hh := hprof hx
      change p * infDist x F * ‖fderiv ℝ (HardyMass.U p F y) x‖ ≤
        ((n : ℝ)-2) * HardyMass.U p F y x at hh
      dsimp [K]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hp).2
      convert hh using 1; ring
    have hηBound : infDist x F * ‖fderiv ℝ (HardyBoundaryCutoff.cutoff F eps) x‖ ≤ 2 := by
      have hh := HardyBoundaryCutoff.cutoff_weighted_fderiv F eps he x
      split_ifs at hh <;> linarith
    have hχBound : infDist x F * ‖fderiv ℝ (HardyMass.cutoff y L) x‖ ≤ B := by
      have hχn := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hχLip
      simp only [mul_one] at hχn
      have hdist : dist x y ≤ Real.exp (2*L) := by
        simpa [dist_comm] using hAnn.2
      exact mul_le_mul (hdr.trans hdist) hχn (norm_nonneg _) (Real.exp_pos _).le
    rw [test_eq_product p L eps hL he F y hy]
    have hh := HardyBoundaryCutoff.profile_cutoff_product_estimate
      (HardyBoundaryCutoff.cutoff F eps) (HardyMass.cutoff y L) (HardyMass.U p F y)
      x (infDist x F) K 2 B hd0.le hη0 hη1 hχ0 hχ1 hU0 hη hχ hUdiff
      hProfBound hηBound hχBound
    have hProd : HardyBoundaryCutoff.cutoff F eps x * HardyMass.cutoff y L x ≤ 1 :=
      (mul_le_mul hη1 hχ1 hχ0 zero_le_one).trans_eq (mul_one _)
    have hMain := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hProd hU0) hK0
    nlinarith
  · rw [indicator_of_notMem hAnn]
    have hnot : x ∉ tsupport (test p L eps F y) := fun h =>
      hAnn (test_tsupport_ann p L eps hL he F y h)
    rw [(HasFDerivAt.of_notMem_tsupport ℝ hnot).fderiv, norm_zero, mul_zero, mul_zero]

/-- Actual weighted mass and energy, using |u| and the normalization
d⁻²(d·‖∇u‖)^p for energy. On Ω this equals the source d^(p−2) energy. -/
def massDensity {n : ℕ} (p : ℝ) (F : Set (E n)) (f : E n → ℝ) (x : E n) : ℝ :=
  (infDist x F ^ 2)⁻¹ * |f x| ^ p

def energyDensity {n : ℕ} (p : ℝ) (F : Set (E n)) (f : E n → ℝ) (x : E n) : ℝ :=
  (infDist x F ^ 2)⁻¹ * (infDist x F * ‖fderiv ℝ f x‖) ^ p

theorem massDensity_nonneg {n : ℕ} (p : ℝ) (F : Set (E n)) (f : E n → ℝ) (x : E n) :
    0 ≤ massDensity p F f x :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)

theorem energyDensity_nonneg {n : ℕ} (p : ℝ) (F : Set (E n)) (f : E n → ℝ) (x : E n) :
    0 ≤ energyDensity p F f x :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (Real.rpow_nonneg (mul_nonneg infDist_nonneg (norm_nonneg _)) _)

theorem energyDensity_eq_source {n : ℕ} (p : ℝ) (F : Set (E n)) (f : E n → ℝ)
    (x : E n) (hd : 0 < infDist x F) :
    energyDensity p F f x = (infDist x F) ^ (p - 2) * ‖fderiv ℝ f x‖ ^ p := by
  unfold energyDensity
  rw [← Real.rpow_natCast, ← Real.rpow_neg hd.le, Real.mul_rpow hd.le (norm_nonneg _),
    ← mul_assoc, ← Real.rpow_add hd]
  norm_num [show (-2 : ℝ) + p = p - 2 by ring]

theorem massDensity_measurable {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n))
    (f : E n → ℝ) (hf : Measurable f) : Measurable (massDensity p F f) := by
  unfold massDensity
  have h1 : Measurable (fun x : E n => (infDist x F ^ 2)⁻¹) :=
    ((Metric.continuous_infDist_pt F).measurable.pow_const 2).inv
  have h2 : Measurable (fun x : E n => |f x| ^ p) := by
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      (Real.continuous_rpow_const hp.le).measurable.comp hf.norm
  exact h1.mul h2

theorem energyDensity_measurable {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n))
    (f : E n → ℝ) : Measurable (energyDensity p F f) := by
  unfold energyDensity
  apply Measurable.mul
  · exact ((Metric.continuous_infDist_pt F).measurable.pow_const 2).inv
  · exact (Real.continuous_rpow_const hp.le).measurable.comp
      ((Metric.continuous_infDist_pt F).measurable.mul (measurable_fderiv ℝ f).norm)

/-- The annular mass density dominates all boundary-cutoff mass densities. -/
theorem mass_density_domination {n : ℕ} (p L eps : ℝ) (hp : 0 < p)
    (hL : 0 < L) (he : 0 < eps) (F : Set (E n)) (y : E n) (hy : y ∈ F)
    (x : E n) :
    massDensity p F (test p L eps F y) x ≤
      (HardyMass.ann y L).indicator (HardyMass.weight p F y) x := by
  classical
  by_cases hAnn : x ∈ HardyMass.ann y L
  · rw [indicator_of_mem hAnn]
    unfold massDensity HardyMass.weight
    rw [test_eq_product p L eps hL he F y hy]
    have hη0 := HardyBoundaryCutoff.cutoff_nonneg F eps x
    have hη1 := HardyBoundaryCutoff.cutoff_le_one F eps x
    have hχ0 := HardyRadialCutoff.chiRad_nonneg L (dist x y)
    have hχ1 := HardyRadialCutoff.chiRad_le_one L (dist x y)
    have hU0 := (HardyMass.U_pos p F y x).le
    have hProd : HardyBoundaryCutoff.cutoff F eps x * HardyMass.cutoff y L x ≤ 1 :=
      (mul_le_mul hη1 hχ1 hχ0 zero_le_one).trans_eq (mul_one _)
    change (infDist x F ^ 2)⁻¹ * |HardyBoundaryCutoff.cutoff F eps x *
      HardyMass.cutoff y L x * HardyMass.U p F y x| ^ p ≤ _
    have hχ0' : 0 ≤ HardyMass.cutoff y L x := hχ0
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hη0 hχ0') hU0)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg hη0 hχ0) hU0)
      (by simpa using mul_le_mul_of_nonneg_right hProd hU0) hp.le
  · rw [indicator_of_notMem hAnn]
    have hx : x ∉ tsupport (test p L eps F y) := fun h =>
      hAnn (test_tsupport_ann p L eps hL he F y h)
    unfold massDensity
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, Real.zero_rpow hp.ne', mul_zero]

/-- Raising the uniform gradient bound to p gives integrable domination by
a constant times the actual fixed-annulus mass density. -/
theorem energy_density_domination {n : ℕ} (hn : 4 ≤ n) (p L : ℝ)
    (hp : 0 < p) (hL : 0 < L) (F : Set (E n)) (hF : IsClosed F)
    (y : E n) (hy : y ∈ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ eps : ℝ, 0 < eps →
      ∀ᵐ x ∂volume.restrict Fᶜ, energyDensity p F (test p L eps F y) x ≤
        C ^ p * (HardyMass.ann y L).indicator (HardyMass.weight p F y) x := by
  classical
  obtain ⟨C, hC, hG⟩ := uniform_gradient_bound hn p L hp hL F hF y hy
  refine ⟨C, hC, ?_⟩
  intro eps he
  rw [ae_restrict_iff' hF.measurableSet.compl]
  filter_upwards [hG eps he] with x hx hx'
  have hg := hx hx'
  by_cases hAnn : x ∈ HardyMass.ann y L
  · rw [indicator_of_mem hAnn] at hg ⊢
    have hg' := Real.rpow_le_rpow (mul_nonneg infDist_nonneg (norm_nonneg _)) hg hp.le
    rw [Real.mul_rpow hC (HardyMass.U_pos p F y x).le] at hg'
    unfold energyDensity HardyMass.weight
    calc
      _ ≤ (infDist x F ^ 2)⁻¹ * (C ^ p * HardyMass.U p F y x ^ p) :=
        mul_le_mul_of_nonneg_left hg' (inv_nonneg.mpr (sq_nonneg _))
      _ = _ := by ring
  · rw [indicator_of_notMem hAnn]
    have hx0 : x ∉ tsupport (test p L eps F y) := fun h =>
      hAnn (test_tsupport_ann p L eps hL he F y h)
    unfold energyDensity
    rw [(HasFDerivAt.of_notMem_tsupport ℝ hx0).fderiv, norm_zero, mul_zero,
      Real.zero_rpow hp.ne', mul_zero, mul_zero]

theorem ann_weight_integrable {n : ℕ} (p L : ℝ) (hp : 0 < p) (hL : 1 ≤ L)
    (F : Set (E n)) (hF : IsClosed F) (y : E n) (hy : y ∈ F) :
    Integrable ((HardyMass.ann y L).indicator (HardyMass.weight p F y)) (volume.restrict Fᶜ) := by
  apply (integrable_indicator_iff (HardyMass.measurable_ann y L)).2
  unfold IntegrableOn
  rw [Measure.restrict_restrict (HardyMass.measurable_ann y L), inter_comm]
  exact (HardyMass.outer_bound p hp F y hF hy L hL).1

/-- Dominated convergence for the actual mass integrals on Ω. -/
theorem boundary_mass_integral_tendsto {n : ℕ} (p L : ℝ) (hp : 0 < p) (hL : 1 ≤ L)
    (F : Set (E n)) (hF : IsClosed F) (y : E n) (hy : y ∈ F)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i) (heconv : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in Fᶜ, massDensity p F (test p L (eps i) F y) x) atTop
      (𝓝 (∫ x in Fᶜ, massDensity p F (radialProfile p L F y) x)) := by
  refine tendsto_integral_of_dominated_convergence
    ((HardyMass.ann y L).indicator (HardyMass.weight p F y)) ?_
    (ann_weight_integrable p L hp hL F hF y hy) ?_ ?_
  · intro i
    obtain ⟨K,hK⟩ := HardyAdmissibleCutoffs.test_lipschitz n p (by linarith : 0 < L) (heps i) F y
    exact (massDensity_measurable p hp F _ hK.continuous.measurable).aestronglyMeasurable
  · intro i
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (massDensity_nonneg p F _ x)]
    exact mass_density_domination p L (eps i) hp (by linarith) (heps i) F y hy x
  · filter_upwards [ae_restrict_mem hF.measurableSet.compl] with x hx
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [test_eventuallyEq_nhds p L (by linarith) F hF y x hy hx eps heps heconv] with i hi
    simp [massDensity, hi.eq_of_nhds]

/-- Dominated convergence for the actual gradient energy integrals on Ω. -/
theorem boundary_energy_integral_tendsto {n : ℕ} (hn : 4 ≤ n) (p L : ℝ)
    (hp : 0 < p) (hL : 1 ≤ L) (F : Set (E n)) (hF : IsClosed F)
    (y : E n) (hy : y ∈ F)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i) (heconv : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in Fᶜ, energyDensity p F (test p L (eps i) F y) x) atTop
      (𝓝 (∫ x in Fᶜ, energyDensity p F (radialProfile p L F y) x)) := by
  obtain ⟨C, hC, hB⟩ := energy_density_domination hn p L hp (by linarith) F hF y hy
  refine tendsto_integral_of_dominated_convergence
    (fun x => C ^ p * (HardyMass.ann y L).indicator (HardyMass.weight p F y) x) ?_
    ((ann_weight_integrable p L hp hL F hF y hy).const_mul _) ?_ ?_
  · intro i
    exact (energyDensity_measurable p hp F _).aestronglyMeasurable
  · intro i
    filter_upwards [hB (eps i) (heps i)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (energyDensity_nonneg p F _ x)]
    exact hx
  · filter_upwards [ae_restrict_mem hF.measurableSet.compl] with x hx
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [test_eventuallyEq_nhds p L (by linarith) F hF y x hy hx eps heps heconv] with i hi
    simp [energyDensity, hi.fderiv_eq (𝕜 := ℝ)]

/-- Actual source denominator of the untruncated radial test is precisely
HardyMass.cutMass, with no remaining abstract identification. -/
theorem radial_mass_eq_cutMass {n : ℕ} (p L : ℝ)
    (F : Set (E n)) (hF : IsClosed F) (y : E n) :
    (∫ x in Fᶜ, massDensity p F (radialProfile p L F y) x) =
      HardyMass.cutMass p F y L := by
  unfold HardyMass.cutMass
  apply setIntegral_congr_fun hF.measurableSet.compl
  intro x _
  unfold massDensity radialProfile HardyMass.weight
  have hc : 0 ≤ HardyMass.cutoff y L x := HardyRadialCutoff.chiRad_nonneg _ _
  have hu : 0 ≤ HardyMass.U p F y x := (HardyMass.U_pos p F y x).le
  rw [abs_of_nonneg (mul_nonneg hc hu), Real.mul_rpow hc hu]
  ring

/-- On Ω, normalized energy integrals are literally the original weighted
source numerator integrals. -/
theorem energyIntegral_eq_source {n : ℕ} (p : ℝ)
    (F : Set (E n)) (hF : IsClosed F) (hFne : F.Nonempty) (f : E n → ℝ) :
    (∫ x in Fᶜ, energyDensity p F f x) =
      ∫ x in Fᶜ, (infDist x F) ^ (p - 2) * ‖fderiv ℝ f x‖ ^ p := by
  apply setIntegral_congr_fun hF.measurableSet.compl
  intro x hx
  exact energyDensity_eq_source p F f x ((hF.notMem_iff_infDist_pos hFne).mp hx)

theorem boundary_cutMass_tendsto {n : ℕ} (p L : ℝ) (hp : 0 < p) (hL : 1 ≤ L)
    (F : Set (E n)) (hF : IsClosed F) (y : E n) (hy : y ∈ F)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i) (heconv : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in Fᶜ, massDensity p F (test p L (eps i) F y) x) atTop
      (𝓝 (HardyMass.cutMass p F y L)) := by
  rw [← radial_mass_eq_cutMass p L F hF y]
  exact boundary_mass_integral_tendsto p L hp hL F hF y hy eps heps heconv

theorem boundary_source_energy_tendsto {n : ℕ} (hn : 4 ≤ n) (p L : ℝ)
    (hp : 0 < p) (hL : 1 ≤ L) (F : Set (E n)) (hF : IsClosed F)
    (y : E n) (hy : y ∈ F)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i) (heconv : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in Fᶜ,
      (infDist x F) ^ (p - 2) * ‖fderiv ℝ (test p L (eps i) F y) x‖ ^ p) atTop
      (𝓝 (∫ x in Fᶜ, (infDist x F) ^ (p - 2) *
        ‖fderiv ℝ (radialProfile p L F y) x‖ ^ p)) := by
  simpa only [energyIntegral_eq_source p F hF ⟨y,hy⟩] using
    boundary_energy_integral_tendsto hn p L hp hL F hF y hy eps heps heconv

end
end HardyCutoffLimit

#print axioms HardyCutoffLimit.test_eq_product
#print axioms HardyCutoffLimit.test_eventuallyEq_nhds
#print axioms HardyCutoffLimit.test_value_tendsto
#print axioms HardyCutoffLimit.test_fderiv_tendsto
#print axioms HardyCutoffLimit.test_tsupport_ann
#print axioms HardyCutoffLimit.uniform_gradient_bound

#print axioms HardyCutoffLimit.massDensity_nonneg
#print axioms HardyCutoffLimit.energyDensity_nonneg
#print axioms HardyCutoffLimit.energyDensity_eq_source
#print axioms HardyCutoffLimit.massDensity_measurable
#print axioms HardyCutoffLimit.energyDensity_measurable
#print axioms HardyCutoffLimit.mass_density_domination
#print axioms HardyCutoffLimit.energy_density_domination
#print axioms HardyCutoffLimit.ann_weight_integrable
#print axioms HardyCutoffLimit.boundary_mass_integral_tendsto
#print axioms HardyCutoffLimit.boundary_energy_integral_tendsto

#print axioms HardyCutoffLimit.radial_mass_eq_cutMass
#print axioms HardyCutoffLimit.energyIntegral_eq_source
#print axioms HardyCutoffLimit.boundary_cutMass_tendsto
#print axioms HardyCutoffLimit.boundary_source_energy_tendsto

end AvkhadievHardyProblem8
