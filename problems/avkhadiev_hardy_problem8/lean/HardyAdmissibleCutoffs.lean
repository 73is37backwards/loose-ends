module
public import problems.avkhadiev_hardy_problem8.lean.HardyProfile
public import problems.avkhadiev_hardy_problem8.lean.HardyRadialCutoff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric
open scoped NNReal
namespace HardyAdmissibleCutoffs

noncomputable def clamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem clamp_mem {lo hi x : ℝ} (h : lo ≤ hi) :
    clamp lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clamp_eq {lo hi x : ℝ} (hl : lo ≤ x) (hh : x ≤ hi) :
    clamp lo hi x = x := by
  simp [clamp, min_eq_right hh, max_eq_right hl]

theorem clamp_eq_low {lo hi x : ℝ} (h : x ≤ lo) :
    clamp lo hi x = lo := by
  exact max_eq_left ((min_le_right _ _).trans h)

theorem clamp_eq_high {lo hi x : ℝ} (h : lo ≤ hi) (hx : hi ≤ x) :
    clamp lo hi x = hi := by
  simp [clamp, min_eq_left hx, max_eq_right h]

theorem clamp_lipschitz (lo hi : ℝ) : LipschitzWith 1 (clamp lo hi) := by
  unfold clamp
  exact ((LipschitzWith.id (α := ℝ)).const_min hi).const_max lo

/-- Composition of a globally Lipschitz map with an outer map Lipschitz on
its range. -/
theorem lip_comp_range {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Y} {g : Y → Z} {s : Set Y} {K C : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzOnWith C g s)
    (hmap : ∀ x, f x ∈ s) :
    LipschitzWith (C * K) (fun x => g (f x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ ≤ (C : ℝ) * dist (f x) (f y) := hg.dist_le_mul _ (hmap x) _ (hmap y)
    _ ≤ C * (K * dist x y) :=
      mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) C.coe_nonneg
    _ = _ := by push_cast; ring

/-- The actual radial cutoff is globally Lipschitz, including at the origin.
Clamp radius to the compact positive annulus before taking its logarithm. -/
theorem chiRad_lipschitz {L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ≥0, LipschitzWith K (HardyRadialCutoff.chiRad L) := by
  let a := Real.exp (-(2 * L))
  let b := Real.exp (2 * L)
  have ha : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_monotone (by linarith)
  have hlog : ContDiffOn ℝ 1 Real.log (Icc a b) := by
    exact contDiff_id.contDiffOn.log (fun x hx => (ha.trans_le hx.1).ne')
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc a b))
    (hlog.locallyLipschitzOn (convex_Icc a b))
  have hlip := lip_comp_range (clamp_lipschitz a b) hK
    (fun x => clamp_mem (x := x) hab)
  have hchi := (HardyRadialCutoff.chiLog_lipschitz hL).comp hlip
  have heq : HardyRadialCutoff.chiRad L =
      (fun r => HardyRadialCutoff.chiLog L (Real.log (clamp a b r))) := by
    funext r
    by_cases hsmall : r ≤ a
    · rw [HardyRadialCutoff.chiRad_zero_small hL hsmall, clamp_eq_low hsmall]
      symm
      apply HardyRadialCutoff.chiLog_eq_zero hL
      dsimp [a]
      rw [Real.log_exp, abs_of_nonpos (by linarith : -(2 * L) ≤ 0)]
      linarith
    · by_cases hlarge : b ≤ r
      · rw [HardyRadialCutoff.chiRad_zero_large hL hlarge, clamp_eq_high hab hlarge]
        symm
        apply HardyRadialCutoff.chiLog_eq_zero hL
        dsimp [b]
        rw [Real.log_exp, abs_of_nonneg (by positivity : 0 ≤ 2 * L)]
      · have hr : 0 < r := ha.trans (lt_of_not_ge hsmall)
        rw [clamp_eq (le_of_not_ge hsmall) (le_of_not_ge hlarge)]
        simp [HardyRadialCutoff.chiRad, hr]
  rw [heq]
  exact ⟨_, hchi⟩

/-- Boundary cutoff: vanishes for d≤eps, equals one for d≥2eps. -/
noncomputable def eta (eps t : ℝ) : ℝ := max 0 (min 1 (t / eps - 1))

theorem eta_nonneg (eps t : ℝ) : 0 ≤ eta eps t := le_max_left _ _

theorem eta_le_one (eps t : ℝ) : eta eps t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem eta_zero {eps t : ℝ} (heps : 0 < eps) (ht : t ≤ eps) :
    eta eps t = 0 := by
  have hh : t / eps ≤ 1 := (div_le_iff₀ heps).2 (by simpa using ht)
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hh))

theorem eta_one {eps t : ℝ} (heps : 0 < eps) (ht : 2 * eps ≤ t) :
    eta eps t = 1 := by
  have hh : 2 ≤ t / eps := (le_div_iff₀ heps).2 ht
  simp [eta, min_eq_left (by linarith : 1 ≤ t / eps - 1)]

theorem eta_lipschitz {eps : ℝ} (heps : 0 < eps) :
    LipschitzWith (Real.toNNReal (1 / eps)) (eta eps) := by
  have hraw : LipschitzWith (Real.toNNReal (1 / eps)) (fun t : ℝ => t / eps - 1) := by
    apply LipschitzWith.of_dist_le'
    intro x y
    simp only [Real.dist_eq]
    rw [show x / eps - 1 - (y / eps - 1) = (x - y) / eps by ring,
      abs_div, abs_of_pos heps]
    ring_nf
    rfl
  exact (hraw.const_min 1).const_max 0

/-- Bounded globally Lipschitz real functions have Lipschitz product. -/
theorem bounded_mul_lipschitz {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {Kf Kg : ℝ≥0} {Bf Bg : ℝ}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => f x * g x) := by
  refine ⟨Real.toNNReal (Bf * Kg + Bg * Kf), ?_⟩
  apply LipschitzWith.of_dist_le'
  intro x y
  have hfd := hf.dist_le_mul x y
  have hgd := hg.dist_le_mul x y
  simp only [Real.dist_eq] at hfd hgd ⊢
  calc
    _ = |f x * (g x - g y) + g y * (f x - f y)| := by congr 1; ring
    _ ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |g y| * |f x - f y| := by rw [abs_mul, abs_mul]
    _ ≤ Bf * ((Kg : ℝ) * dist x y) + Bg * ((Kf : ℝ) * dist x y) :=
      add_le_add (mul_le_mul (hBf x) hgd (abs_nonneg _) ((abs_nonneg _).trans (hBf x)))
        (mul_le_mul (hBg y) hfd (abs_nonneg _) ((abs_nonneg _).trans (hBg y)))
    _ = _ := by ring

/-- Positive two-coordinate profile on a compact rectangular range. -/
noncomputable def profilePair (n p : ℝ) (z : ℝ × ℝ) : ℝ :=
  HardyProfile.profile n p Prod.fst Prod.snd z

theorem profilePair_pos (n p : ℝ) (z : ℝ × ℝ) : 0 < profilePair n p z :=
  HardyProfile.profile_pos _ _ _ _ _

theorem profilePair_smooth {n p loD loR hi : ℝ}
    (hd : 0 < loD) (hr : 0 < loR) :
    ContDiffOn ℝ 1 (profilePair n p) (Icc loD hi ×ˢ Icc loR hi) := by
  let S := Icc loD hi ×ˢ Icc loR hi
  have hf : ContDiffOn ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) S := contDiff_fst.contDiffOn
  have hg : ContDiffOn ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) S := contDiff_snd.contDiffOn
  have hfpos : ∀ z ∈ S, 0 < z.1 := fun z hz => hd.trans_le hz.1.1
  have hgpos : ∀ z ∈ S, 0 < z.2 := fun z hz => hr.trans_le hz.2.1
  have h1 := (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => 2 / p) S).mul
    (hf.log (fun z hz => (hfpos z hz).ne'))
  have h2 := (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => (4 - n) / p) S).mul
    (hg.log (fun z hz => (hgpos z hz).ne'))
  have h3 := (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => 4 / p) S).mul
    ((hg.add hf).log (fun z hz => (add_pos (hgpos z hz) (hfpos z hz)).ne'))
  exact ((h1.add h2).sub h3).exp

/-- Clamp both distance arguments to a compact positive rectangle. The upper
bound is harmless on the active region because d≤r when y lies in F. -/
noncomputable def upperRadius (L eps : ℝ) : ℝ := max eps (Real.exp (2 * L))

noncomputable def testProfile {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p L eps : ℝ) (F : Set V) (y x : V) : ℝ :=
  profilePair n p (clamp eps (upperRadius L eps) (Metric.infDist x F),
    clamp (Real.exp (-(2 * L))) (upperRadius L eps) (dist x y))

/-- The clamped profile is globally Lipschitz and globally bounded. -/
theorem testProfile_lipschitz_bounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p : ℝ) {L eps : ℝ} (hL : 0 < L) (heps : 0 < eps) (F : Set V) (y : V) :
    ∃ K : ℝ≥0, ∃ B : ℝ, LipschitzWith K (testProfile n p L eps F y) ∧
      ∀ x, |testProfile n p L eps F y x| ≤ B := by
  let a := Real.exp (-(2 * L))
  let b := upperRadius L eps
  have ha : 0 < a := Real.exp_pos _
  have hab : a ≤ b := (Real.exp_monotone (by linarith : -(2 * L) ≤ 2 * L)).trans
    (le_max_right _ _)
  have heb : eps ≤ b := le_max_left _ _
  let S := Icc eps b ×ˢ Icc a b
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ S := (convex_Icc eps b).prod (convex_Icc a b)
  have hF := profilePair_smooth (n := n) (p := p) (hi := b) heps ha
  have hS : S.Nonempty := ⟨(eps,a), ⟨⟨le_rfl,heb⟩,⟨le_rfl,hab⟩⟩⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hcompact (hF.locallyLipschitzOn hconv)
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn hS hF.continuousOn
  let w := fun x : V => (clamp eps b (Metric.infDist x F), clamp a b (dist x y))
  have hw : LipschitzWith 1 w := by
    have hh := ((clamp_lipschitz eps b).comp (Metric.lipschitz_infDist_pt F)).prodMk
      ((clamp_lipschitz a b).comp (LipschitzWith.dist_left y))
    simpa [w, Function.comp_def] using hh
  have hwS : ∀ x : V, w x ∈ S := fun x => ⟨clamp_mem heb, clamp_mem hab⟩
  have htest : LipschitzWith (K * 1) (testProfile n p L eps F y) := by
    change LipschitzWith (K * 1) (fun x => profilePair n p (w x))
    exact lip_comp_range hw hK hwS
  refine ⟨K * 1, profilePair n p z, htest, ?_⟩
  intro x
  change |profilePair n p (w x)| ≤ profilePair n p z
  rw [abs_of_pos (profilePair_pos _ _ _)]
  exact hmax (hwS x)

/-- Actual global test, extended to all of V via nonsingular clamped profile. -/
noncomputable def test {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p L eps : ℝ) (F : Set V) (y x : V) : ℝ :=
  HardyRadialCutoff.chiRad L (dist x y) * eta eps (Metric.infDist x F) *
    testProfile n p L eps F y x

/-- The test is globally Lipschitz, not merely locally Lipschitz on Ω. -/
theorem test_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p : ℝ) {L eps : ℝ} (hL : 0 < L) (heps : 0 < eps) (F : Set V) (y : V) :
    ∃ K : ℝ≥0, LipschitzWith K (test n p L eps F y) := by
  obtain ⟨Kr, hr⟩ := chiRad_lipschitz hL
  have hr' := hr.comp (LipschitzWith.dist_left y)
  have hd' := (eta_lipschitz heps).comp (Metric.lipschitz_infDist_pt F)
  have hrB (x : V) : |HardyRadialCutoff.chiRad L (dist x y)| ≤ 1 := by
    rw [abs_of_nonneg (HardyRadialCutoff.chiRad_nonneg _ _)]
    exact HardyRadialCutoff.chiRad_le_one _ _
  have hdB (x : V) : |eta eps (Metric.infDist x F)| ≤ 1 := by
    rw [abs_of_nonneg (eta_nonneg _ _)]
    exact eta_le_one _ _
  obtain ⟨Krd, hrd⟩ := bounded_mul_lipschitz hr' hd' hrB hdB
  have hrdB (x : V) :
      |HardyRadialCutoff.chiRad L (dist x y) * eta eps (Metric.infDist x F)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hrB x) (hdB x) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  obtain ⟨Kp, B, hp, hpB⟩ := testProfile_lipschitz_bounded n p hL heps F y
  exact bounded_mul_lipschitz hrd hp hrdB hpB

/-- Clamping is exactly irrelevant after multiplying by the two cutoffs. -/
theorem test_eq_unclamped {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p : ℝ) {L eps : ℝ} (hL : 0 < L) (heps : 0 < eps)
    {F : Set V} {y : V} (hy : y ∈ F) (x : V) :
    test n p L eps F y x = HardyRadialCutoff.chiRad L (dist x y) *
      eta eps (Metric.infDist x F) *
      HardyProfile.profile n p (fun z => Metric.infDist z F) (fun z => dist z y) x := by
  by_cases hr0 : dist x y ≤ Real.exp (-(2 * L))
  · simp [test, HardyRadialCutoff.chiRad_zero_small hL hr0]
  by_cases hr1 : Real.exp (2 * L) ≤ dist x y
  · simp [test, HardyRadialCutoff.chiRad_zero_large hL hr1]
  by_cases hd0 : Metric.infDist x F ≤ eps
  · simp [test, eta_zero heps hd0]
  have hdr := Metric.infDist_le_dist_of_mem (x := x) hy
  have hrB : dist x y ≤ upperRadius L eps :=
    (le_of_not_ge hr1).trans (le_max_right _ _)
  have hdB : Metric.infDist x F ≤ upperRadius L eps := hdr.trans hrB
  unfold test testProfile
  rw [clamp_eq (le_of_not_ge hd0) hdB, clamp_eq (le_of_not_ge hr0) hrB]
  rfl

/-- Support lies in a fixed closed radial annulus and stays at least eps away
from the actual closed complement. -/
theorem test_support_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p : ℝ) {L eps : ℝ} (hL : 0 < L) (heps : 0 < eps) (F : Set V) (y : V) :
    Function.support (test n p L eps F y) ⊆
      {x | Real.exp (-(2 * L)) ≤ dist x y ∧
        dist x y ≤ Real.exp (2 * L) ∧ eps ≤ Metric.infDist x F} := by
  intro x hx
  change test n p L eps F y x ≠ 0 at hx
  refine ⟨le_of_not_gt fun h => hx ?_, le_of_not_gt fun h => hx ?_,
    le_of_not_gt fun h => hx ?_⟩
  · simp [test, HardyRadialCutoff.chiRad_zero_small hL h.le]
  · simp [test, HardyRadialCutoff.chiRad_zero_large hL h.le]
  · simp [test, eta_zero heps h.le]

/-- Topological support (not just nonzero points) stays in the same set. -/
theorem test_tsupport_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p : ℝ) {L eps : ℝ} (hL : 0 < L) (heps : 0 < eps) (F : Set V) (y : V) :
    tsupport (test n p L eps F y) ⊆
      {x | Real.exp (-(2 * L)) ≤ dist x y ∧
        dist x y ≤ Real.exp (2 * L) ∧ eps ≤ Metric.infDist x F} := by
  let S := {x : V | Real.exp (-(2 * L)) ≤ dist x y ∧
        dist x y ≤ Real.exp (2 * L) ∧ eps ≤ Metric.infDist x F}
  have hS : IsClosed S :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      ((isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
        (isClosed_le continuous_const (Metric.lipschitz_infDist_pt F).continuous))
  change closure (Function.support (test n p L eps F y)) ⊆ S
  exact (closure_mono (test_support_subset n p hL heps F y)).trans hS.closure_eq.le

/-- Compact topological support contained in the open complement of F. -/
theorem test_admissible_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (n p : ℝ) {L eps : ℝ} (hL : 0 < L) (heps : 0 < eps)
    (F : Set V) (y : V) :
    HasCompactSupport (test n p L eps F y) ∧
      tsupport (test n p L eps F y) ⊆ Fᶜ := by
  have hsup := test_tsupport_subset n p hL heps F y
  constructor
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall y (Real.exp (2 * L)))
    intro x hx
    exact (test_support_subset n p hL heps F y hx).2.1
  · intro x hx
    change x ∉ F
    intro hxF
    have hh := (hsup hx).2.2
    rw [Metric.infDist_zero_of_mem hxF] at hh
    linarith

/-- A sufficiently small boundary cutoff agrees pointwise with the radial
profile test on the interior. This equality is exact, not an asymptotic
estimate. -/
theorem test_eq_radial_of_small_eps {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p : ℝ) {L eps : ℝ} (hL : 0 < L) (heps : 0 < eps)
    {F : Set V} {y : V} (hy : y ∈ F) (x : V)
    (hsmall : 2 * eps ≤ Metric.infDist x F) :
    test n p L eps F y x = HardyRadialCutoff.chiRad L (dist x y) *
      HardyProfile.profile n p (fun z => Metric.infDist z F) (fun z => dist z y) x := by
  rw [test_eq_unclamped n p hL heps hy, eta_one heps hsmall, mul_one]

/-- Every point in the radial core, with positive distance and sufficiently
small eps, witnesses that the test is nonzero. -/
theorem test_pos_in_core {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p : ℝ) {L eps : ℝ} (hL : 0 < L) (heps : 0 < eps)
    {F : Set V} (hF : IsClosed F) {y x : V} (hy : y ∈ F) (hx : x ∉ F)
    (hcore : |Real.log (dist x y)| ≤ L)
    (hsmall : 2 * eps ≤ Metric.infDist x F) :
    0 < test n p L eps F y x := by
  have hdpos : 0 < Metric.infDist x F :=
    (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx
  have hrpos : 0 < dist x y := hdpos.trans_le (Metric.infDist_le_dist_of_mem hy)
  rw [test_eq_radial_of_small_eps n p hL heps hy x hsmall,
    HardyRadialCutoff.chiRad_eq_one hL hrpos hcore, one_mul]
  exact HardyProfile.profile_pos _ _ _ _ _

/-- Fixing one interior point, all sufficiently large L and sufficiently
small positive eps give nonzero tests. -/
theorem eventually_nonzero_test {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n p : ℝ) {F : Set V} (hF : IsClosed F) {y x : V} (hy : y ∈ F) (hx : x ∉ F) :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ eps : ℝ, 0 < eps →
      2 * eps ≤ Metric.infDist x F → 0 < test n p L eps F y x := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    Filter.eventually_ge_atTop |Real.log (dist x y)|] with L hL hcore
  intro eps heps hd
  exact test_pos_in_core n p hL heps hF hy hx hcore hd

end HardyAdmissibleCutoffs

#print axioms HardyAdmissibleCutoffs.chiRad_lipschitz
#print axioms HardyAdmissibleCutoffs.eta_lipschitz
#print axioms HardyAdmissibleCutoffs.eta_zero
#print axioms HardyAdmissibleCutoffs.eta_one
#print axioms HardyAdmissibleCutoffs.bounded_mul_lipschitz
#print axioms HardyAdmissibleCutoffs.profilePair_smooth
#print axioms HardyAdmissibleCutoffs.testProfile_lipschitz_bounded
#print axioms HardyAdmissibleCutoffs.test_lipschitz
#print axioms HardyAdmissibleCutoffs.test_eq_unclamped
#print axioms HardyAdmissibleCutoffs.test_support_subset
#print axioms HardyAdmissibleCutoffs.test_tsupport_subset
#print axioms HardyAdmissibleCutoffs.test_admissible_support

#print axioms HardyAdmissibleCutoffs.test_eq_radial_of_small_eps
#print axioms HardyAdmissibleCutoffs.test_pos_in_core
#print axioms HardyAdmissibleCutoffs.eventually_nonzero_test
#print axioms HardyAdmissibleCutoffs.clamp_mem
#print axioms HardyAdmissibleCutoffs.clamp_eq
#print axioms HardyAdmissibleCutoffs.clamp_eq_low
#print axioms HardyAdmissibleCutoffs.clamp_eq_high
#print axioms HardyAdmissibleCutoffs.clamp_lipschitz
#print axioms HardyAdmissibleCutoffs.lip_comp_range
#print axioms HardyAdmissibleCutoffs.eta_nonneg
#print axioms HardyAdmissibleCutoffs.eta_le_one
#print axioms HardyAdmissibleCutoffs.profilePair_pos

end AvkhadievHardyProblem8
