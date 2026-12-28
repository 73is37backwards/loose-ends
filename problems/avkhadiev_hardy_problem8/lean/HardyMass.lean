module
public import problems.avkhadiev_hardy_problem8.lean.HardyProfile
public import problems.avkhadiev_hardy_problem8.lean.HardyAnnulus
public import problems.avkhadiev_hardy_problem8.lean.HardyRadialCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace HardyMass
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def U {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) : E n → ℝ :=
  HardyProfile.profile n p (fun x => Metric.infDist x F) (fun x => Metric.infDist x {y})

def weight {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (x : E n) : ℝ :=
  (Metric.infDist x F ^ 2)⁻¹ * (U p F y x) ^ p

def ann {n : ℕ} (y : E n) (L : ℝ) : Set (E n) :=
  HardyAnnulus.annulus y (Real.exp (-2*L)) (Real.exp (2*L))

def cutoff {n : ℕ} (y : E n) (L : ℝ) (x : E n) : ℝ :=
  HardyRadialCutoff.chiRad L (dist x y)

def outerMass {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) : ℝ :=
  ∫ x in Fᶜ ∩ ann y L, weight p F y x

def cutMass {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) : ℝ :=
  ∫ x in Fᶜ, (cutoff y L x)^p * weight p F y x

theorem U_pos {n : ℕ} (p : ℝ) (F : Set (E n)) (y x : E n) :
    0 < U p F y x := HardyProfile.profile_pos _ _ _ _ _

theorem measurable_U {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) :
    Measurable (U p F y) := by
  unfold U HardyProfile.profile
  fun_prop

theorem measurable_weight {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y : E n) :
    Measurable (weight p F y) := by
  unfold weight
  apply Measurable.mul
  · exact ((Metric.continuous_infDist_pt F).measurable.pow_const 2).inv
  · exact (Real.continuous_rpow_const hp.le).measurable.comp (measurable_U p F y)

theorem weight_nonneg {n : ℕ} (p : ℝ) (F : Set (E n)) (y x : E n) :
    0 ≤ weight p F y x := mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (Real.rpow_nonneg (U_pos p F y x).le p)

theorem weight_pos {n : ℕ} (p : ℝ) (F : Set (E n)) (y x : E n)
    (hF : IsClosed F) (hy : y ∈ F) (hx : x ∉ F) :
    0 < weight p F y x := by
  have hd := (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx
  exact mul_pos (inv_pos.mpr (pow_pos hd 2)) (Real.rpow_pos_of_pos (U_pos p F y x) p)

theorem weight_bound {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y x : E n)
    (hF : IsClosed F) (hy : y ∈ F) (hx : x ∉ F) :
    weight p F y x ≤ (dist y x)^(-(n:ℝ)) := by
  have hd := (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx
  have hxy : x ≠ y := by intro h; exact hx (h ▸ hy)
  have hr : 0 < dist x y := dist_pos.mpr hxy
  unfold weight U HardyProfile.profile
  dsimp only
  rw [Metric.infDist_singleton, ← Real.rpow_natCast, ← Real.rpow_neg hd.le]
  norm_num
  rw [dist_comm y x]
  simpa [Real.rpow_neg hd.le, Real.rpow_neg hr.le, Real.rpow_natCast] using
    HardyProfile.profile_mass_bound n p _ _ hp hd hr

theorem measurable_ann {n : ℕ} (y : E n) (L : ℝ) : MeasurableSet (ann y L) := by
  change MeasurableSet {x | Real.exp (-2*L) ≤ dist y x ∧ dist y x ≤ Real.exp (2*L)}
  exact (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet.inter
    (isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet

theorem ann_mono {n : ℕ} (y : E n) {L L' : ℝ} (h : L ≤ L') : ann y L ⊆ ann y L' := by
  intro x hx
  exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans hx.1,
    hx.2.trans (Real.exp_le_exp.mpr (by linarith))⟩

theorem outer_bound {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y : E n)
    (hF : IsClosed F) (hy : y ∈ F) (L : ℝ) (hL : 1 ≤ L) :
    IntegrableOn (weight p F y) (Fᶜ ∩ ann y L) ∧
    outerMass p F y L ≤ (10*(Real.exp 1)^n*(volume (closedBall (0:E n) 1)).toReal)*L := by
  let N := ⌈L⌉₊
  have hN : 1 ≤ N := Nat.ceil_pos.mpr (by linarith)
  have hNL : L ≤ (N:ℝ) := Nat.le_ceil L
  have hN2 : (N:ℝ) ≤ 2*L := (Nat.ceil_lt_add_one (by linarith : 0 ≤ L)).le.trans (by linarith)
  have hAnn : IntegrableOn (fun x : E n => (dist y x)^(-(n:ℝ))) (ann y (N:ℝ)) := by
    simp_rw [Real.rpow_neg dist_nonneg, Real.rpow_natCast]
    exact HardyAnnulus.annulus_integrable y N hN
  have hsmall : Fᶜ ∩ ann y L ⊆ ann y (N:ℝ) := inter_subset_right.trans (ann_mono y hNL)
  have hMeas : MeasurableSet (Fᶜ ∩ ann y L) := hF.measurableSet.compl.inter (measurable_ann y L)
  have hI : IntegrableOn (weight p F y) (Fᶜ ∩ ann y L) := by
    apply (hAnn.mono_set hsmall).mono' (measurable_weight p hp F y).aestronglyMeasurable
    rw [ae_restrict_iff' hMeas]
    filter_upwards with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p F y x)]
    exact weight_bound p hp F y x hF hy hx.1
  refine ⟨hI,?_⟩
  unfold outerMass
  calc
    _ ≤ ∫ x in Fᶜ ∩ ann y L, (dist y x)^(-(n:ℝ)) := by
      exact setIntegral_mono_on hI (hAnn.mono_set hsmall) hMeas fun x hx =>
        weight_bound p hp F y x hF hy hx.1
    _ ≤ ∫ x in ann y (N:ℝ), (dist y x)^(-(n:ℝ)) := by
      exact setIntegral_mono_set hAnn (ae_of_all _ (fun x => Real.rpow_nonneg dist_nonneg _))
        (ae_of_all _ hsmall)
    _ ≤ (5*(Real.exp 1)^n*(volume (closedBall (0:E n) 1)).toReal)*(N:ℝ) :=
      HardyAnnulus.annulus_integral_rpow_bound y N hN
    _ ≤ _ := by
      calc
        _ ≤ (5*(Real.exp 1)^n*(volume (closedBall (0:E n) 1)).toReal)*(2*L) :=
          mul_le_mul_of_nonneg_left hN2 (by positivity)
        _ = _ := by ring

theorem cutoff_nonneg {n : ℕ} (y x : E n) (L : ℝ) :
    0 ≤ cutoff y L x := HardyRadialCutoff.chiRad_nonneg _ _

theorem cutoff_le_one {n : ℕ} (y x : E n) (L : ℝ) :
    cutoff y L x ≤ 1 := HardyRadialCutoff.chiRad_le_one _ _

theorem cutoff_mono {n : ℕ} (y x : E n) {L L' : ℝ} (hL : 0 < L)
    (hLL' : L ≤ L') : cutoff y L x ≤ cutoff y L' x := by
  unfold cutoff HardyRadialCutoff.chiRad
  split_ifs with h
  · have hh : |Real.log (dist x y)| / L' ≤ |Real.log (dist x y)| / L :=
      div_le_div_of_nonneg_left (abs_nonneg _) hL hLL'
    unfold HardyRadialCutoff.chiLog
    exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left hh _))
  · exact le_rfl

theorem cutoff_zero_outside {n : ℕ} (y x : E n) (L : ℝ) (hL : 0 < L)
    (hx : x ∉ ann y L) : cutoff y L x = 0 := by
  by_contra hn
  have hh := HardyRadialCutoff.chiRad_support hL hn
  apply hx
  exact ⟨by simpa only [dist_comm y x, neg_mul] using hh.1, by simpa only [dist_comm y x] using hh.2⟩

theorem measurable_cutoff {n : ℕ} (y : E n) (L : ℝ) (hL : 0 < L) :
    Measurable (cutoff y L) := by
  exact ((HardyRadialCutoff.chiRad_continuous hL).comp
    (continuous_id.dist continuous_const)).measurable

def cutIntegrand {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) (x : E n) : ℝ :=
  (cutoff y L x)^p * weight p F y x

theorem cutIntegrable {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y : E n)
    (hF : IsClosed F) (hy : y ∈ F) (L : ℝ) (hL : 1 ≤ L) :
    IntegrableOn (cutIntegrand p F y L) Fᶜ := by
  have hL0 : 0 < L := by linarith
  let μ : Measure (E n) := volume.restrict Fᶜ
  have hW : IntegrableOn (weight p F y) (ann y L) μ := by
    unfold μ IntegrableOn
    rw [Measure.restrict_restrict (measurable_ann y L), inter_comm]
    exact (outer_bound p hp F y hF hy L hL).1
  have hsub : Function.support (cutIntegrand p F y L) ⊆ ann y L := by
    intro x hx
    by_contra h
    exact hx (by simp [cutIntegrand, cutoff_zero_outside y x L hL0 h, Real.zero_rpow hp.ne'])
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  apply hW.mono'
  · exact ((Real.continuous_rpow_const hp.le).measurable.comp
      (measurable_cutoff y L hL0)).mul (measurable_weight p hp F y)
      |>.aestronglyMeasurable
  · filter_upwards with x
    have hc := Real.rpow_le_rpow (cutoff_nonneg y x L) (cutoff_le_one y x L) hp.le
    rw [Real.one_rpow] at hc
    change ‖(cutoff y L x)^p * weight p F y x‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (cutoff_nonneg y x L) _) (weight_nonneg p F y x))]
    exact mul_le_of_le_one_left (weight_nonneg p F y x) hc

theorem cutMass_nonneg {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) :
    0 ≤ cutMass p F y L :=
  integral_nonneg_of_ae (ae_of_all _ fun x =>
    mul_nonneg (Real.rpow_nonneg (cutoff_nonneg y x L) _) (weight_nonneg p F y x))

theorem cutMass_mono {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y : E n)
    (hF : IsClosed F) (hy : y ∈ F) {L L' : ℝ} (hL : 1 ≤ L) (hLe : L ≤ L') :
    cutMass p F y L ≤ cutMass p F y L' := by
  apply integral_mono_ae (cutIntegrable p hp F y hF hy L hL)
    (cutIntegrable p hp F y hF hy L' (hL.trans hLe))
  filter_upwards with x
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (cutoff_nonneg y x L) (cutoff_mono y x (by linarith) hLe) hp.le)
    (weight_nonneg p F y x)

theorem cutoff_double_one {n : ℕ} (y x : E n) {L : ℝ} (hL : 0 < L) (hx : x ∈ ann y L) :
    cutoff y (2*L) x = 1 := by
  have hr : 0 < dist x y := by
    rw [dist_comm x y]
    exact (Real.exp_pos _).trans_le hx.1
  have h1 : -(2*L) ≤ Real.log (dist x y) :=
    (Real.le_log_iff_exp_le hr).mpr (by simpa [dist_comm] using hx.1)
  have h2 : Real.log (dist x y) ≤ 2*L :=
    (Real.log_le_iff_le_exp hr).mpr (by simpa [dist_comm] using hx.2)
  exact HardyRadialCutoff.chiRad_eq_one (by linarith) hr (abs_le.mpr ⟨h1,h2⟩)

theorem outer_le_double_cut {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y : E n)
    (hF : IsClosed F) (hy : y ∈ F) (L : ℝ) (hL : 1 ≤ L) :
    outerMass p F y L ≤ cutMass p F y (2*L) := by
  have hI := cutIntegrable p hp F y hF hy (2*L) (by linarith)
  unfold outerMass cutMass
  calc
    _ = ∫ x in Fᶜ ∩ ann y L, cutIntegrand p F y (2*L) x := by
      apply setIntegral_congr_fun (hF.measurableSet.compl.inter (measurable_ann y L))
      intro x hx
      simp [cutIntegrand, cutoff_double_one y x (by linarith) hx.2]
    _ ≤ _ := setIntegral_mono_set hI (ae_of_all _ fun x =>
      mul_nonneg (Real.rpow_nonneg (cutoff_nonneg y x (2*L)) _) (weight_nonneg p F y x))
      (ae_of_all _ inter_subset_left)

theorem cutMass_pos_eventually {n : ℕ} (p : ℝ) (hp : 0 < p) (F : Set (E n)) (y : E n)
    (hF : IsClosed F) (hy : y ∈ F) (hΩ : Fᶜ.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, c ≤ cutMass p F y L := by
  obtain ⟨x₀,hx₀⟩ := hΩ
  let L₀ := |Real.log (dist x₀ y)|+1
  have hL₀ : 1 ≤ L₀ := by dsimp [L₀]; linarith [abs_nonneg (Real.log (dist x₀ y))]
  have hxy : x₀ ≠ y := by intro h; exact hx₀ (h ▸ hy)
  have hχ : cutoff y L₀ x₀ = 1 :=
    HardyRadialCutoff.chiRad_eq_one (by linarith) (dist_pos.mpr hxy)
      (by dsimp [L₀]; linarith)
  let A := Fᶜ ∩ {x | 0 < cutoff y L₀ x}
  have hAopen : IsOpen A := hF.isOpen_compl.inter
    (isOpen_lt continuous_const ((HardyRadialCutoff.chiRad_continuous (by linarith : 0 < L₀)).comp
      (continuous_id.dist continuous_const)))
  have hAne : A.Nonempty := ⟨x₀, hx₀, by simp [hχ]⟩
  have hApos : 0 < volume A := hAopen.measure_pos _ hAne
  have hAsub : A ⊆ Function.support (cutIntegrand p F y L₀) ∩ Fᶜ := by
    intro x hx
    refine ⟨?_,hx.1⟩
    exact (mul_pos (Real.rpow_pos_of_pos hx.2 p) (weight_pos p F y x hF hy hx.1)).ne'
  have hpos : 0 < cutMass p F y L₀ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (f := cutIntegrand p F y L₀)
      (ae_of_all _ fun x => mul_nonneg (Real.rpow_nonneg (cutoff_nonneg y x L₀) _)
        (weight_nonneg p F y x)) (cutIntegrable p hp F y hF hy L₀ hL₀)).mpr
    exact hApos.trans_le (measure_mono hAsub)
  refine ⟨cutMass p F y L₀,hpos,?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL
  exact cutMass_mono p hp F y hF hy hL₀ hL

#print axioms cutIntegrable
#print axioms cutMass_mono
#print axioms outer_le_double_cut
#print axioms cutMass_pos_eventually
#print axioms weight_bound
#print axioms outer_bound
end
end HardyMass

end AvkhadievHardyProblem8
