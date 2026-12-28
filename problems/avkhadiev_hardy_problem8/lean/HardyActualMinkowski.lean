module
public import problems.avkhadiev_hardy_problem8.lean.HardyMass
public import problems.avkhadiev_hardy_problem8.lean.HardyLpBridge
public import problems.avkhadiev_hardy_problem8.lean.HardyRadialMassGradient
public import problems.avkhadiev_hardy_problem8.lean.HardyCutoff
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure Metric Set Filter Topology
open scoped ENNReal
namespace HardyActualMinkowski
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cutEnergy {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) : ℝ :=
  ∫ x in Fᶜ, (Metric.infDist x F)^(p-2) *
    ‖fderiv ℝ (fun z => HardyMass.cutoff y L z * HardyMass.U p F y z) x‖^p

def e {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) (x : E n) : ℝ :=
  (Metric.infDist x F)^(1-2/p) *
    ‖fderiv ℝ (fun z => HardyMass.cutoff y L z * HardyMass.U p F y z) x‖

def g {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) (x : E n) : ℝ :=
  ((n:ℝ)-2)/p * (Metric.infDist x F)^(-2/p) * HardyMass.cutoff y L x * HardyMass.U p F y x

def h {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) : E n → ℝ :=
  (HardyMass.ann y L).indicator (fun x => (1/L)*(Metric.infDist x F)^(-2/p)*HardyMass.U p F y x)

/-- The nonnegative normalization transforms the exact differential estimate
into the ordinary Lp triangle inequality under the domain-restricted measure. -/
theorem ae_split {n : ℕ} (hn : 4 ≤ n) (p : ℝ) (hp : 0 < p) (F : Set (E n))
    (hF : IsClosed F) (y : E n) (hy : y ∈ F) (L : ℝ) (hL : 0 < L) :
    ∀ᵐ x ∂(volume.restrict Fᶜ), |e p F y L x| ≤ g p F y L x + h p F y L x := by
  classical
  have hsplit := HardyRadialMassGradient.radial_product_gradient_ae hn p hp F hF y hy L hL
  filter_upwards [ae_restrict_of_ae hsplit, ae_restrict_mem hF.measurableSet.compl] with x hx hnot
  have hd : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hnot
  have hh := hx hnot
  let r := Metric.infDist x F
  let A := HardyMass.cutoff y L x
  let U := HardyMass.U p F y x
  let N := ‖fderiv ℝ (fun z => HardyMass.cutoff y L z * HardyMass.U p F y z) x‖
  have heq : r^(1-2/p) = r^(-2/p)*r := by
    rw [← Real.rpow_add_one hd.ne']
    congr 1
    ring
  have h' : r*N ≤ ((n:ℝ)-2)/p*A*U + (HardyMass.ann y L).indicator (fun z => (1/L)*HardyMass.U p F y z) x := hh
  have hmul := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hd.le (-2/p))
  change |r^(1-2/p)*N| ≤ ((n:ℝ)-2)/p*r^(-2/p)*A*U + h p F y L x
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hd.le _) (norm_nonneg _)), heq, mul_assoc]
  by_cases hm : x ∈ HardyMass.ann y L
  · rw [indicator_of_mem hm] at hmul
    unfold h
    rw [indicator_of_mem hm]
    convert hmul using 1; ring
  · rw [indicator_of_notMem hm] at hmul
    unfold h
    rw [indicator_of_notMem hm]
    convert hmul using 1; ring

/-- Exact normalizing real-power identity for energy. -/
theorem e_power {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y : E n) (L : ℝ)
    (x : E n) (hd : 0 < Metric.infDist x F) :
    ‖e p F y L x‖^p = (Metric.infDist x F)^(p-2) *
      ‖fderiv ℝ (fun z => HardyMass.cutoff y L z * HardyMass.U p F y z) x‖^p := by
  unfold e
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hd.le _) (norm_nonneg _)),
    Real.mul_rpow (Real.rpow_nonneg hd.le _) (norm_nonneg _), ← Real.rpow_mul hd.le]
  congr 2
  field_simp

/-- Exact inverse weight cancellation for mass. -/
theorem distance_pow_cancel (r p : ℝ) (hr : 0 < r) (hp : 0 < p) :
    (r^(-2/p))^p = (r^2)⁻¹ := by
  rw [← Real.rpow_mul hr.le, div_mul_cancel₀ _ hp.ne', Real.rpow_neg hr.le]
  norm_num

theorem g_power {n : ℕ} (hn : 4 ≤ n) (p : ℝ) (hp : 0 < p) (F : Set (E n))
    (y : E n) (L : ℝ) (x : E n) (hd : 0 < Metric.infDist x F) :
    ‖g p F y L x‖^p = (((n:ℝ)-2)/p)^p * HardyMass.cutIntegrand p F y L x := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : 0 ≤ (((n:ℝ)-2)/p) := div_nonneg (by linarith) hp.le
  have hr := Real.rpow_nonneg hd.le (-2/p)
  have hA := HardyMass.cutoff_nonneg y x L
  have hU := (HardyMass.U_pos p F y x).le
  unfold g
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk hr) hA) hU),
    Real.mul_rpow (mul_nonneg (mul_nonneg hk hr) hA) hU,
    Real.mul_rpow (mul_nonneg hk hr) hA, Real.mul_rpow hk hr, distance_pow_cancel _ p hd hp]
  unfold HardyMass.cutIntegrand HardyMass.weight
  ring

theorem h_power {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y : E n) (L : ℝ)
    (hL : 0 < L) (x : E n) (hd : 0 < Metric.infDist x F) :
    ‖h p F y L x‖^p = (1/L)^p * (HardyMass.ann y L).indicator (HardyMass.weight p F y) x := by
  classical
  by_cases hx : x ∈ HardyMass.ann y L
  · unfold h
    rw [indicator_of_mem hx, indicator_of_mem hx]
    have hL' := div_nonneg (show 0 ≤ (1:ℝ) by norm_num) hL.le
    have hr := Real.rpow_nonneg hd.le (-2/p)
    have hU := (HardyMass.U_pos p F y x).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hL' hr) hU),
      Real.mul_rpow (mul_nonneg hL' hr) hU, Real.mul_rpow hL' hr, distance_pow_cancel _ p hd hp]
    unfold HardyMass.weight
    ring
  · unfold h
    rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, Real.zero_rpow hp.ne', mul_zero]

/-- The actual weighted Hardy energy of the radial profile obeys the sharp
Minkowski upper bound, using the previously verified derivative split and
actual domain-restricted mass integrability. This also establishes energy
integrability, not merely a bound on a possibly undefined integral. -/
theorem cutEnergy_minkowski {n : ℕ} (hn : 4 ≤ n) (p : ℝ) (hp : 1 ≤ p)
    (F : Set (E n)) (hF : IsClosed F) (y : E n) (hy : y ∈ F) (L : ℝ) (hL : 1 ≤ L) :
    IntegrableOn (fun x => (Metric.infDist x F)^(p-2) *
      ‖fderiv ℝ (fun z => HardyMass.cutoff y L z * HardyMass.U p F y z) x‖^p) Fᶜ ∧
    (cutEnergy p F y L)^(1/p) ≤
      (((n:ℝ)-2)/p)*(HardyMass.cutMass p F y L)^(1/p) +
      (1/L)*(HardyMass.outerMass p F y L)^(1/p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hL0 : 0 < L := by linarith
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  let K := ((n:ℝ)-2)/p
  have hk : 0 ≤ K := div_nonneg (by linarith) hp0.le
  have hL' := div_nonneg (show 0 ≤ (1:ℝ) by norm_num) hL0.le
  let ν : Measure (E n) := volume.restrict Fᶜ
  have hdpos : ∀ᵐ x ∂ν, 0 < Metric.infDist x F := by
    filter_upwards [ae_restrict_mem hF.measurableSet.compl (μ := (volume : Measure (E n)))] with x hx
    exact (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx
  have hpow (a : ℝ) : AEStronglyMeasurable (fun x : E n => (Metric.infDist x F)^a) ν := by
    apply ContinuousOn.aestronglyMeasurable _ hF.measurableSet.compl
    exact (Metric.continuous_infDist_pt F).continuousOn.rpow_const (fun x hx =>
      Or.inl ((hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx).ne')
  have hme : AEStronglyMeasurable (e p F y L) ν := by
    unfold e
    exact (hpow _).mul ((measurable_fderiv ℝ _).norm.aestronglyMeasurable)
  have hmg : AEStronglyMeasurable (g p F y L) ν := by
    unfold g
    exact (((aestronglyMeasurable_const (b := K)).mul (hpow _)).mul
      (HardyMass.measurable_cutoff y L hL0).aestronglyMeasurable).mul
        (HardyMass.measurable_U p F y).aestronglyMeasurable
  have hmh : AEStronglyMeasurable (h p F y L) ν := by
    unfold h
    have hb : AEStronglyMeasurable (fun x : E n => (1/L)*(Metric.infDist x F)^(-2/p)*HardyMass.U p F y x) ν :=
      ((aestronglyMeasurable_const (b := 1/L)).mul (hpow _)).mul (HardyMass.measurable_U p F y).aestronglyMeasurable
    exact (hb.aemeasurable.indicator (HardyMass.measurable_ann y L)).aestronglyMeasurable
  have hg0 : ∀ᵐ x ∂ν, 0 ≤ g p F y L x := by
    filter_upwards [hdpos] with x hx
    exact mul_nonneg (mul_nonneg (mul_nonneg hk (Real.rpow_nonneg hx.le _))
      (HardyMass.cutoff_nonneg y x L)) (HardyMass.U_pos p F y x).le
  have hh0 : ∀ᵐ x ∂ν, 0 ≤ h p F y L x := by
    filter_upwards [hdpos] with x hx
    unfold h
    by_cases hmem : x ∈ HardyMass.ann y L
    · rw [indicator_of_mem hmem]
      exact mul_nonneg (mul_nonneg hL' (Real.rpow_nonneg hx.le _)) (HardyMass.U_pos p F y x).le
    · rw [indicator_of_notMem hmem]
  have hgi : Integrable (fun x => ‖g p F y L x‖^p) ν := by
    have hi := (HardyMass.cutIntegrable p hp0 F y hF hy L hL).const_mul (K^p)
    apply hi.congr
    filter_upwards [hdpos] with x hx
    exact (g_power hn p hp0 F y L x hx).symm
  have hW : IntegrableOn (HardyMass.weight p F y) (HardyMass.ann y L) ν := by
    unfold ν IntegrableOn
    rw [Measure.restrict_restrict (HardyMass.measurable_ann y L), inter_comm]
    exact (HardyMass.outer_bound p hp0 F y hF hy L hL).1
  have hhi : Integrable (fun x => ‖h p F y L x‖^p) ν := by
    have hi := (hW.integrable_indicator (HardyMass.measurable_ann y L)).const_mul ((1/L)^p)
    apply hi.congr
    filter_upwards [hdpos] with x hx
    exact (h_power p hp0 F y L hL0 x hx).symm
  have hsplit : ∀ᵐ x ∂ν, ‖e p F y L x‖ ≤ g p F y L x + h p F y L x := by
    simpa only [Real.norm_eq_abs] using ae_split hn p hp0 F hF y hy L hL0
  obtain ⟨hei,hupper⟩ := HardyLpBridge.root_minkowski_cutoff_ae ν p hp (e p F y L) (g p F y L) (h p F y L)
    hme hmg hmh hgi hhi hg0 hh0 hsplit
  have hEe : (fun x => ‖e p F y L x‖^p) =ᵐ[ν] (fun x => (Metric.infDist x F)^(p-2)*
      ‖fderiv ℝ (fun z => HardyMass.cutoff y L z * HardyMass.U p F y z) x‖^p) := by
    filter_upwards [hdpos] with x hx
    exact e_power p hp0 F y L x hx
  have hEg : (fun x => g p F y L x^p) =ᵐ[ν] (fun x => K^p*HardyMass.cutIntegrand p F y L x) := by
    filter_upwards [hdpos,hg0] with x hx hgx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hgx] using g_power hn p hp0 F y L x hx
  have hEh : (fun x => h p F y L x^p) =ᵐ[ν] (fun x => (1/L)^p*(HardyMass.ann y L).indicator (HardyMass.weight p F y) x) := by
    filter_upwards [hdpos,hh0] with x hx hhx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hhx] using h_power p hp0 F y L hL0 x hx
  refine ⟨hei.congr hEe,?_⟩
  rw [integral_congr_ae hEe, integral_congr_ae hEg, integral_congr_ae hEh, integral_const_mul, integral_const_mul,
    integral_indicator (HardyMass.measurable_ann y L)] at hupper
  have hm : 0 ≤ HardyMass.cutMass p F y L := HardyMass.cutMass_nonneg p F y L
  have ho : 0 ≤ HardyMass.outerMass p F y L := integral_nonneg_of_ae (ae_of_all _ (HardyMass.weight_nonneg p F y))
  have heq : ν.restrict (HardyMass.ann y L) = volume.restrict (Fᶜ ∩ HardyMass.ann y L) := by
    unfold ν
    rw [Measure.restrict_restrict (HardyMass.measurable_ann y L), inter_comm]
  rw [heq] at hupper
  change (cutEnergy p F y L)^(1/p) ≤ (K^p * HardyMass.cutMass p F y L)^(1/p) +
    ((1/L)^p * HardyMass.outerMass p F y L)^(1/p) at hupper
  rw [Real.mul_rpow (Real.rpow_nonneg hk _) hm, Real.mul_rpow (Real.rpow_nonneg hL' _) ho,
    ← Real.rpow_mul hk, ← Real.rpow_mul hL', mul_div_cancel₀ _ hp0.ne', Real.rpow_one, Real.rpow_one] at hupper
  exact hupper

#print axioms cutEnergy_minkowski
#print axioms ae_split
#print axioms e_power
#print axioms distance_pow_cancel
#print axioms g_power
#print axioms h_power
end
end HardyActualMinkowski

end AvkhadievHardyProblem8
