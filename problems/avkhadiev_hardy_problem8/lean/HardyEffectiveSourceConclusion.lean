module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourcePaths
public import problems.avkhadiev_hardy_problem8.lean.HardySourceCrosswalk
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal ContDiff Topology
namespace HardyEffectiveSourceConclusion
noncomputable section
open Classical HardyEffectiveSourceWeights HardyEffectiveSourceTests HardyEffectiveSourcePaths
open HardyGlobalPathComplete HardyEffectivePathData HardyEffectiveFinal HardyEffectiveTransportConstants HardyWeightedOperator
abbrev E := HardyEffectiveSourceWeights.E3
set_option maxRecDepth 20000

/-- All geometric data required by the effective theorem. No test-dependent
inequality, norm estimate, or assertion concerning the Hardy constant is
present here. The path witnesses specify actual Lipschitz curves. -/
structure Geometry (F : Set E) (I : Type*) where
  anchor : ℕ → E
  scale : ℕ → ℝ
  scale_pos : ∀ i, 0 < scale i
  anchor_clearance : ∀ i, scale i ≤ infDist (anchor i) F
  locallyFinite : ∀ K : Set E, IsCompact K → K ⊆ Fᶜ → {i | anchor i ∈ K}.Finite
  t : Finset I
  t_nonempty : t.Nonempty
  child : ℕ×I ↪ ℕ
  child_scale : ∀ i, ∀ j ∈ t, scale (child (i,j))=(2:ℝ)^(-256:ℤ)*scale i
  L : I → ℝ
  lengths : ∀ j ∈ t, 0 ≤ L j ∧ L j ≤ 180
  Z : ℝ
  Z_def : Z = ∑ j ∈ t, (2:ℝ)^(-256:ℤ)*Real.exp (-L j)
  branching : 1+(2:ℝ)^(-13:ℤ) < Z
  Z_upper : Real.log Z ≤ 180
  cover : ℕ → Set E
  edgeBall : ℕ → Set E
  coverBall : ℕ → Set E
  cover_meas : ∀ i, MeasurableSet (cover i)
  edgeBall_meas : ∀ i, MeasurableSet (edgeBall i)
  coverBall_meas : ∀ i, MeasurableSet (coverBall i)
  edgeBall_sub : ∀ i, edgeBall i ⊆ Fᶜ
  coverBall_sub : ∀ i, coverBall i ⊆ Fᶜ
  cover_eq : (⋃ i, cover i) = Fᶜ
  cover_volume : ∀ i, (HardySmoothingNorm.weightedMeasure F) (cover i) ≤ ENNReal.ofReal coverK*ENNReal.ofReal (scale i)
  edge_overlap : ∀ x, (∑' i, (edgeBall i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ ENNReal.ofReal edgeM
  cover_overlap : ∀ x, (∑' i, (coverBall i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ ENNReal.ofReal coverM
  edge_path : ∀ i j, j ∈ t → Nonempty (PathWitness F (edgeBall i) (anchor i) (anchor (child (i,j))) (L j))
  cover_path : ∀ i x, x ∈ cover i → Nonempty (PathWitness F (coverBall i) (anchor i) x (D+1))

theorem gibbs_normalized {F : Set E} {I : Type*} (P : Geometry F I) :
    ∑ j ∈ P.t, gibbsWeight ((2:ℝ)^(-256:ℤ)) P.Z (P.L j) = 1 := by
  have hZ : 0 < P.Z := by linarith [P.branching, show 0 < (2:ℝ)^(-13:ℤ) by positivity]
  unfold gibbsWeight
  rw [← Finset.sum_div, ← P.Z_def, div_self hZ.ne']

/-- For every actual compact C¹ source test on the complement, explicit
geometric witnesses imply the strict effective weighted norm inequality.
The smoothing, anchor finiteness, weighted path estimates, C/D/E and final
norm estimate are proved internally. -/
theorem source_per_test {F : Set E} (hF : IsClosed F) (hne : F.Nonempty) {I : Type*}
    (P : Geometry F I) (p : ℝ) (hp : (2:ℝ)^640 ≤ p) (u : E → ℝ)
    (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ) (hu0 : u ≠ 0) :
    eLpNorm u (ENNReal.ofReal p) (HardySmoothingNorm.weightedMeasure F) ≤
      ENNReal.ofReal (p*(1-(2:ℝ)^(-24:ℤ))) *
        eLpNorm (kernel F u) (ENNReal.ofReal p) (HardySmoothingNorm.weightedMeasure F) := by
  let μ := HardySmoothingNorm.weightedMeasure F
  let v := HardySmoothingError.smoothed F alpha u
  let V := fun i => v (P.anchor i)
  let f := power F u p
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hp1 : 1 ≤ p := (show (1:ℝ) ≤ 2^640 from one_le_pow₀ (by norm_num)).trans hp
  have hv : Measurable v := HardySmoothingError.smoothed_measurable F alpha u hu.continuous
  have hV : weightedNorm (fun i => ENNReal.ofReal (P.scale i)) V p ≠ ⊤ :=
    sampled_norm_finite F hF hne u hcomp hs hu0 P.anchor P.scale p hp0 P.locallyFinite
  have hG : (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) ≠ ⊤ := by
    change (∫⁻ x, ENNReal.ofReal (power F u p x) ∂μ)^(1/p) ≠ ⊤
    rw [lintegral_energy_eq F hF hne u hu hcomp hs p hp0]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hG_eq : eLpNorm (kernel F u) (ENNReal.ofReal p) μ =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) := by
    rw [source_energy_norm F hF hne u hu hcomp hs p hp0]
    change _ = (∫⁻ x, ENNReal.ofReal (power F u p x) ∂μ)^(1/p)
    rw [lintegral_energy_eq F hF hne u hu hcomp hs p hp0]
  have hSmooth : eLpNorm (u-v) (ENNReal.ofReal p) μ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) := by
    rw [← hG_eq]
    exact HardySmoothingNorm.smoothing_eLpNorm F hF hne u hu p hp1
  have hfint := weighted_energy_integrable F hF hne u hu hcomp hs p hp0
  rw [hG_eq]
  apply HardyEffectivePathDataSupport.per_test_from_path_data μ u v hv f (power_measurable F u hu p) (power_nonneg F u p)
    P.cover P.edgeBall P.coverBall P.cover_meas P.edgeBall_meas P.coverBall_meas _ P.t P.child P.scale V P.L P.Z p hp
    P.t_nonempty P.branching P.Z_upper P.scale_pos P.child_scale P.lengths (gibbs_normalized P) hV hG
    (fun _ => hfint.integrableOn) (fun _ => hfint.integrableOn) _ P.edge_overlap P.cover_overlap _ _ hSmooth
  · rw [P.cover_eq]
    exact weighted_compl_restrict F hF
  · intro i
    exact (measure_mono (HardyGlobalAssembly.cell_subset P.cover i)).trans (P.cover_volume i)
  · intro i j hj
    exact source_edge_bound F (P.edgeBall i) hF hne (P.edgeBall_meas i) (P.edgeBall_sub i)
      u hu hcomp hs (P.anchor i) (P.anchor (P.child (i,j))) (P.L j) (P.scale i) p
      (P.lengths j hj).1 (P.lengths j hj).2 (P.scale_pos i) (P.anchor_clearance i) hp1 (P.edge_path i j hj)
  · intro i x hx
    have hh := source_path_bound F (P.coverBall i) hF hne (P.coverBall_meas i) (P.coverBall_sub i)
      u hu hcomp hs (P.anchor i) x (D+1) (P.scale i) p (by linarith [D_large])
      (P.scale_pos i) (P.anchor_clearance i) hp1 (P.cover_path i x (HardyGlobalAssembly.cell_subset P.cover i hx))
    rw [abs_sub_comm] at hh
    exact hh

/-- Raise the source weighted norm inequality to p to get the actual
energy/mass quotient. No assertion about sourceConstant is assumed. -/
theorem quotient_from_norm (F : Set E) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ) (hu0 : u ≠ 0)
    (p Q : ℝ) (hp : 0 < p) (hQ : 0 < Q)
    (hn : eLpNorm u (ENNReal.ofReal p) (HardySmoothingNorm.weightedMeasure F) ≤
      ENNReal.ofReal Q*eLpNorm (kernel F u) (ENNReal.ofReal p) (HardySmoothingNorm.weightedMeasure F)) :
    (1/Q)^p ≤ HardySmoothAdmissibility.hardyEnergy volume F p u/HardySmoothAdmissibility.hardyMass volume F p u := by
  let M := HardySmoothAdmissibility.hardyMass volume F p u
  let J := HardySmoothAdmissibility.hardyEnergy volume F p u
  have hM : 0 < M := HardyQuotient.hardyMass_pos volume F hF hne p hp u hu.continuous hcomp hs hu0
  have hJ : 0 ≤ J := HardyQuotient.hardyEnergy_nonneg volume F p u
  rw [source_mass_norm F hF hne u hu hcomp hs p hp, source_energy_norm F hF hne u hu hcomp hs p hp] at hn
  have hh := ENNReal.rpow_le_rpow hn hp.le
  change ((ENNReal.ofReal M)^(1/p))^p ≤ (ENNReal.ofReal Q*(ENNReal.ofReal J)^(1/p))^p at hh
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1/p*p=1 by field_simp, ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hQ.le hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hQ.le _)] at hh
  have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hQ.le _) hJ)).1 hh
  change (1/Q)^p ≤ J/M
  apply (le_div_iff₀ hM).2
  rw [Real.div_rpow zero_le_one hQ.le, Real.one_rpow]
  have hQp : 0 < Q^p := Real.rpow_pos_of_pos hQ _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hQp).2 (by simpa only [one_mul,mul_comm] using h)

/-- The literal original frontier-distance, gradient Hardy constant.
The theorem derives its lower bound for every proper closed complement
with the specified geometric witnesses, and strict failure of 1/p^p. -/
theorem source_constant_lower {F : Set E} (hF : IsClosed F) (hne : F.Nonempty) (hΩ : Fᶜ.Nonempty)
    {I : Type*} (P : Geometry F I) (p : ℝ) (hp : (2:ℝ)^640 ≤ p) :
    (1/(p*(1-(2:ℝ)^(-24:ℤ))))^p ≤ HardySourceCrosswalk.sourceConstant Fᶜ p := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hQ : 0 < p*(1-(2:ℝ)^(-24:ℤ)) := mul_pos hp0 (by norm_num)
  rw [HardySourceCrosswalk.sourceConstant_eq Fᶜ hF.isOpen_compl (by
    intro h; rw [← compl_compl F, h, compl_univ] at hne; exact not_nonempty_empty hne) p, compl_compl]
  unfold HardyQuotient.hardyConstant
  apply le_csInf (HardyQuotient.quotients_nonempty volume 1 F hF hΩ p)
  rintro q ⟨u,hu,rfl⟩
  obtain ⟨huc,hcomp,hs,hu0⟩ := hu
  exact quotient_from_norm F hF hne u huc hcomp hs hu0 p _ hp0 hQ
    (source_per_test hF hne P p hp u huc hcomp hs hu0)

theorem source_constant_strict {F : Set E} (hF : IsClosed F) (hne : F.Nonempty) (hΩ : Fᶜ.Nonempty)
    {I : Type*} (P : Geometry F I) (p : ℝ) (hp : (2:ℝ)^640 ≤ p) :
    (1/p)^p < HardySourceCrosswalk.sourceConstant Fᶜ p := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hQ : 0 < p*(1-(2:ℝ)^(-24:ℤ)) := mul_pos hp0 (by norm_num)
  apply lt_of_lt_of_le _ (source_constant_lower hF hne hΩ P p hp)
  apply Real.rpow_lt_rpow (by positivity) _ hp0
  exact (div_lt_div_iff_of_pos_left zero_lt_one hp0 hQ).2
    (by nlinarith [mul_pos hp0 (show (0:ℝ)<2^(-24:ℤ) by positivity)])

#print axioms gibbs_normalized
#print axioms source_per_test
#print axioms quotient_from_norm
#print axioms source_constant_lower
#print axioms source_constant_strict
end
end HardyEffectiveSourceConclusion

end AvkhadievHardyProblem8
